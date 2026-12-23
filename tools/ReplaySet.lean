/-
ReplaySet: kernel replay of a listed set of modules, using only the compiled files of their own import
closure.

  lean --run ReplaySet.lean plan   SETFILE PLANFILE          (SETFILE: one module name per line)
  lean --run ReplaySet.lean decls  PLANFILE
  lean --run ReplaySet.lean replay PLANFILE [--corrupt NAME]

`plan` loads the full import closure of the listed modules, checks the boundary between trusted and checked
modules, checks that no other module of the closure imports a listed one, and writes the plan: the modules to
load (L), then the listed modules in import order (S).
`decls` reads the compiled files of the S modules, without checking anything, and prints for each the number
of its constants and a fingerprint of their names.
`replay` loads the L modules from their compiled files and replays every constant of the S modules through
the kernel with `Lean.Kernel.Environment.replay`, in order. The steps are separate processes so that each
compiled file is mapped into memory once. A module that is only loaded in one run is replayed in another;
the runs together cover every checked module (see `check_coverage.py`).

A constant is taken from the most private compiled part of its module (`.olean.private` when present), as
`leanchecker` does. `--corrupt NAME` is the negative control: before replay, the value of theorem NAME is
replaced by the value of a theorem of another type, and the run must then fail.

Lean's replay passes over three kinds of constant without saying so. They are handled here as follows.
* `unsafe` and `partial` constants are not kernel-checked. Each is printed as REPLAY-SKIP with the reason.
  No kernel-checked constant can refer to one.
* A theorem with the name and type of one already loaded (a private theorem stored in two modules) is checked
  here on its own, under a temporary name, and counted as `duplicates`.
After each module, every other constant must be present in the kernel environment. Axioms declared by a checked
module are printed as REPLAY-AXIOM. For each module, replayed + duplicates + skipped is its number of constants,
and the fingerprint of those names must equal the one from `decls`; `check_coverage.py` compares the two.

Derived from ReplayClosure.lean of the G32 release.
-/
import Lean
import Lean.Replay
open Lean

/-- Trusted side: an explicit allowlist of upstream root namespaces (Lean core and the packages pinned in
`lake-manifest.json`, other than HodgeConjecture). Every other module, whatever its namespace, is checked. -/
def trustedRoots : List Name :=
  [`Init, `Std, `Lean, `Lake, `Mathlib, `Batteries, `Aesop, `Qq, `ProofWidgets, `Plausible, `ImportGraph,
   `LeanSearchClient, `Verso, `Cli, `MD4Lean, `SubVerso, `Illuminate, `LeanChecker, `LeanExport]

def isChecked (m : Name) : Bool :=
  !(trustedRoots.contains m.getRoot)

unsafe def moduleConstants (m : Name) : IO (Array (Name × ConstantInfo)) := do
  let mFile ← findOLean m
  let mut fnames := #[mFile]
  let sFile := OLeanLevel.server.adjustFileName mFile
  if (← sFile.pathExists) then
    fnames := fnames.push sFile
    let pFile := OLeanLevel.private.adjustFileName mFile
    if (← pFile.pathExists) then
      fnames := fnames.push pFile
  let parts ← readModuleDataParts fnames
  match parts[parts.size - 1]? with
  | some (d, _) => return d.constNames.zip d.constants
  | none => throw <| IO.userError s!"failed to read module data of {m}"

/-- Number of names, and a fingerprint that does not depend on their order. -/
def fingerprint (names : Array Name) : String :=
  let s := (names.map toString).qsort (· < ·)
  s!"{s.size} {s.foldl (fun h x => mixHash h (hash x)) (7 : UInt64)}"

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem" | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot" | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor" | .recInfo _ => "recursor"

def fail (s : String) : IO UInt32 := do
  IO.println s
  return 2

unsafe def plan (setFile planFile : String) : IO UInt32 := do
  let listed0 := (((← IO.FS.readFile setFile).splitOn "\n").map (fun l => l.trimAscii.toString)).filter (· != "")
  if listed0.isEmpty then return ← fail "REPLAY-BOUNDARY-ERROR empty set"
  let env ← importModules (listed0.toArray.map fun r => { module := r.toName }) {} 0 (loadExts := false)
  let order : Array Name := env.header.moduleNames
  let mut inSet : NameSet := {}
  for r in listed0 do inSet := inSet.insert r.toName
  -- A module is checked if its root is not allowlisted, or if it imports (transitively) a checked module.
  let mut checkedSet : NameSet := {}
  for h : idx in [0:order.size] do
    let m := order[idx]
    let imps := env.header.moduleData[idx]!.imports
    if isChecked m || imps.any (fun im => checkedSet.contains im.module) then
      checkedSet := checkedSet.insert m
    if !inSet.contains m then
      for im in imps do
        if inSet.contains im.module then
          return ← fail s!"REPLAY-BOUNDARY-ERROR loaded module {m} imports listed module {im.module}"
  for m in order do
    if !checkedSet.contains m &&
        (!(trustedRoots.contains m.getRoot) || (`HodgeLean).isPrefixOf m || (`HodgeConjecture).isPrefixOf m) then
      return ← fail s!"REPLAY-BOUNDARY-ERROR {m} is trusted"
  let listed := order.filter (fun m => inSet.contains m && checkedSet.contains m)
  if listed.size != listed0.length then
    return ← fail s!"REPLAY-BOUNDARY-ERROR {listed0.length} modules listed, {listed.size} found among the checked modules"
  let loaded := order.filter (fun m => !inSet.contains m)
  let out := (loaded.map fun m => s!"L {m}") ++ (listed.map fun m => s!"S {m}")
  IO.FS.writeFile planFile ("\n".intercalate out.toList ++ "\n")
  let nc := (loaded.filter fun m => checkedSet.contains m).size
  IO.println s!"REPLAY-PLAN-OK loaded={loaded.size} (of these {nc} checked in other runs) listed={listed.size}"
  return 0

def readPlan (planFile : String) : IO (Array Name × Array Name) := do
  let mut base : Array Name := #[]
  let mut listed : Array Name := #[]
  for l in (← IO.FS.readFile planFile).splitOn "\n" do
    match l.splitOn " " with
    | ["L", m] => base := base.push m.toName
    | ["S", m] => listed := listed.push m.toName
    | [""] => pure ()
    | _ => throw <| IO.userError s!"REPLAY-PLAN-ERROR {l}"
  if listed.isEmpty then throw <| IO.userError "REPLAY-PLAN-ERROR no listed module"
  return (base, listed)

unsafe def decls (planFile : String) : IO UInt32 := do
  let (_, listed) ← readPlan planFile
  for m in listed do
    IO.println s!"REPLAY-DECLS {m} {fingerprint ((← moduleConstants m).map (·.1))}"
  IO.println s!"REPLAY-DECLS-OK listed={listed.size}"
  return 0

unsafe def replaySet (planFile : String) (corrupt : Option Name) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let (base, listed) ← readPlan planFile
  let baseEnv ← importModules (base.map fun m => { module := m }) {} 0 (loadExts := false)
  IO.println s!"REPLAY-BASE loaded in {(← IO.monoMsNow) - t0} ms; base modules={baseEnv.header.moduleNames.size}"
  if baseEnv.header.moduleNames.size != base.size then
    return ← fail s!"REPLAY-BOUNDARY-ERROR base environment has {baseEnv.header.moduleNames.size} modules, expected {base.size}"
  let mut kenv := baseEnv.toKernelEnv
  let mut total := 0
  let mut dups := 0
  let mut skips := 0
  let mut donor : Option Expr := none
  let mut corrupted := false
  for m in listed do
    let t1 ← IO.monoMsNow
    let cs ← moduleConstants m
    let mut newConstants : Std.HashMap Name ConstantInfo := {}
    for (n, ci) in cs do
      let mut ci' := ci
      if let .thmInfo t := ci then
        if corrupt == some n then
          let some v := donor | return ← fail s!"REPLAY-CORRUPT no donor proof found before {n}"
          IO.println s!"REPLAY-CORRUPT replaced the value of {n}"
          ci' := .thmInfo { t with value := v }
          corrupted := true
        if corrupt.isSome && donor.isNone && t.type != .const ``True [] then
          donor := some (.const ``True.intro [])
      newConstants := newConstants.insert n ci'
    if newConstants.size != cs.size then
      IO.println s!"REPLAY-COUNT-MISMATCH {m} module_data={cs.size} distinct={newConstants.size}"
      return 3
    let old := kenv
    let duplicate := cs.filterMap fun (n, _) => if (old.find? n).isSome then some n else none
    try
      kenv ← kenv.replay newConstants
    catch e =>
      let msg := (toString e).replace "\n" " | "
      IO.println s!"REPLAY-FAIL module={m} after {total} constants: {msg}"
      return 1
    -- Completeness: each constant is in the kernel environment, checked as a duplicate, or skipped by name.
    let dupSet : NameSet := duplicate.foldl (·.insert ·) {}
    let mut accounted : Array Name := #[]
    let mut replayed := 0
    let mut dup := 0
    let mut skipped := 0
    for (n, _) in cs do
      let some ci := newConstants[n]? | unreachable!
      if ci.isUnsafe || ci.isPartial then
        IO.println s!"REPLAY-SKIP {m} {if ci.isUnsafe then "unsafe" else "partial"} {n}"
        skipped := skipped + 1
      else if dupSet.contains n then
        let .thmInfo t := ci | do
          IO.println s!"REPLAY-FAIL module={m} duplicate {kindOf ci} {n}"
          return 1
        let t' := { t with name := n ++ `replayDuplicate, all := [n ++ `replayDuplicate] }
        match kenv.addDeclCore 0 0 (.thmDecl t') (cancelTk? := none) with
        | .ok _ => dup := dup + 1
        | .error e =>
          let msg := (← (e.toMessageData {}).toString).replace "\n" " | "
          IO.println s!"REPLAY-FAIL module={m} duplicate theorem {n}: {msg}"
          return 1
      else
        let some ci' := kenv.find? n | do
          IO.println s!"REPLAY-FAIL module={m} not in the kernel environment after replay: {n}"
          return 1
        if kindOf ci' != kindOf ci || ci'.levelParams != ci.levelParams || ci'.type != ci.type then
          IO.println s!"REPLAY-FAIL module={m} differs from the replayed constant: {n}"
          return 1
        if ci matches .axiomInfo _ then IO.println s!"REPLAY-AXIOM {m} {n}"
        replayed := replayed + 1
      accounted := accounted.push n
    total := total + replayed
    dups := dups + dup
    skips := skips + skipped
    IO.println s!"REPLAY-MODULE {m} replayed={replayed} duplicates={dup} skipped={skipped} decls={fingerprint accounted} ms={(← IO.monoMsNow) - t1}"
    (← IO.getStdout).flush
  if corrupt.isSome && !corrupted then
    return ← fail "REPLAY-CORRUPT the named theorem is not in the listed modules"
  IO.println s!"REPLAY-OK replayed_modules={listed.size} constants={total} duplicates={dups} skipped={skips} ms={(← IO.monoMsNow) - t0}"
  return 0

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  match args with
  | ["plan", s, p] => plan s p
  | ["decls", p] => decls p
  | ["replay", p] => replaySet p none
  | ["replay", p, "--corrupt", n] => replaySet p (some n.toName)
  | _ => fail "usage: ReplaySet.lean plan SETFILE PLANFILE | decls PLANFILE | replay PLANFILE [--corrupt NAME]"
