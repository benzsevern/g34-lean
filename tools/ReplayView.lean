/-
ReplayView: kernel replay of a listed set of modules, using only the compiled files of their own import closure, each
module against its imports as the build saw them.

  lean --run ReplayView.lean plan      SETFILE PLANFILE          (SETFILE: one module name per line)
  lean --run ReplayView.lean decls     PLANFILE
  lean --run ReplayView.lean interface PLANFILE [--corrupt NAME]
  lean --run ReplayView.lean replay    PLANFILE [--corrupt NAME]
  lean --run ReplayView.lean one       MODULE   [--corrupt NAME]   (used by `replay`)

`plan` loads the full import closure of the listed modules, checks the boundary between trusted and checked
modules, checks that no other module of the closure imports a listed one, and writes the plan: the modules to
load (L), then the listed modules in import order (S). Lean refuses here a name that has two meanings.
`decls` reads the compiled files of the S modules, without checking anything, and prints for each the number
of its constants and a fingerprint of their names.
`interface` checks, for every module of the plan (Lean core and Mathlib included), that each constant of the exported
part is also in the most private part, and is either identical there or is an axiom standing for a theorem, definition or
opaque constant of the same name, universe parameters, type and safety. So an importer never relies on anything that is
not in the private part, which is what is checked (or trusted).
`replay` checks each S module in a process of its own (`one`), in the environment in which the build checked it:
`importModules` on the module's own import lines, at level `.exported` for a file with the `module` keyword and `.private`
otherwise, as in `Lean.Elab.processHeaderCore`. There a theorem, or a definition whose body is not exported, is an axiom of
the same name and type. The constants of the module itself come from its most private part (`.olean.private` when present),
and every one goes through the kernel with `Lean.Kernel.Environment.replay`.
A module that is only loaded in one run is replayed in another; the runs together cover every checked module
(see `check_coverage.py`).

`--corrupt NAME` is the negative control. `replay`: the value of theorem NAME is replaced by the value of a theorem of
another type. `interface`: the exported type of NAME is replaced by `True`. The run must then fail.

Lean's replay passes over three kinds of constant without saying so. They are handled here as follows.
* `unsafe` and `partial` constants are not kernel-checked. Each is printed as REPLAY-SKIP with the reason, and must be
  absent from the kernel environment. No kernel-checked constant can then refer to one.
* A theorem with the name and type of one already loaded (a private theorem stored in two modules) is checked
  here on its own, under a temporary name, and counted as `duplicates`.
After each module, every other constant must be present in the kernel environment and equal, as a whole, to the one in the
file. Axioms declared by a checked module are printed as REPLAY-AXIOM. For each module, replayed + duplicates + skipped is
its number of constants, and the fingerprint of those names must equal the one from `decls` and the one that
`ScanBuild.lean` makes from the build archive; `check_coverage.py` compares the three.
Axioms that a proof uses are not followed here: `ScanBuild.lean` does that.

Derived from ReplaySet.lean of this repository (commit 687e2be28e5e8ceb9eaf50d25ac90b9822ab12f7), and through it from
ReplayClosure.lean of the G32 release.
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

/-- All compiled parts of `m`, the exported one first. Refuses a file with the `module` keyword that lacks one of its three
parts: without the private part, the exported constants would be compared with themselves and taken for the real ones. -/
unsafe def partsOf (m : Name) : IO (Array ModuleData) := do
  let mFile ← findOLean m
  let mut fnames := #[mFile]
  for l in [OLeanLevel.server, OLeanLevel.private] do
    let f := l.adjustFileName mFile
    if (← f.pathExists) then fnames := fnames.push f
  let parts := (← readModuleDataParts fnames).map (·.1)
  let want := if parts.any (·.isModule) then 3 else 1
  if parts.size != want then throw <| IO.userError s!"{m} has {parts.size} of its {want} parts"
  return parts

unsafe def moduleConstants (m : Name) : IO (Array (Name × ConstantInfo)) := do
  let d := (← partsOf m).back!
  return d.constNames.zip d.constants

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

unsafe def replayOne (m : Name) (corrupt : Option Name) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let some (pub, _) := (← readModuleDataParts #[← findOLean m])[0]? | return ← fail s!"REPLAY-FAIL no data for {m}"
  let isModule := pub.isModule
  let imports := pub.imports.map fun i : Import => { i with module := i.module.toString.toName }
  let baseEnv ← importModules imports {} 0 (loadExts := false) (level := if isModule then .exported else .private)
  IO.println s!"REPLAY-VIEW {m} imports loaded {if isModule then "as exported" else "in full"} in {(← IO.monoMsNow) - t0} ms; modules={baseEnv.header.moduleNames.size}"
  -- Refuses constants that come from an `.ir` file: a module reached only through `meta import` is read from there, and
  -- neither `interface` nor the replay of that module opens this file. Lean itself writes no constants into it.
  for i in baseEnv.header.modules, d in baseEnv.header.moduleData do
    if !i.hasData && d.constants.size + d.constNames.size != 0 then
      return ← fail s!"REPLAY-FAIL module={m}: constants of {i.module} come from its .ir file"
  let listed := #[m]
  let mut kenv := baseEnv.toKernelEnv
  let mut total := 0
  let mut dups := 0
  let mut skips := 0
  let mut donor : Option Expr := if corrupt.isSome then some (.const ``True.intro []) else none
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
        -- Refuses a constant that is skipped by its mark although the kernel made one of that name (a recursor or
        -- constructor marked unsafe in the file): importers would use the one in the file, which nothing has checked.
        if (kenv.find? n).isSome then
          return ← fail s!"REPLAY-FAIL module={m} skipped as unsafe or partial, but the kernel has it: {n}"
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
        -- Refuses any difference from the kernel's own constant, the header of an inductive type (numParams, numIndices,
        -- isRec) included: importers read it from the file.
        if ci' != ci then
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
  IO.println s!"REPLAY-ONE-OK constants={total} duplicates={dups} skipped={skips} ms={(← IO.monoMsNow) - t0}"
  return 0

/-- Replays each listed module in a process of its own and adds up the totals. -/
def replaySet (planFile : String) (corrupt : Option String) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let (base, listed) ← readPlan planFile
  IO.println s!"REPLAY-BASE one process per module; loaded={base.size} listed={listed.size}"
  let tool := (← IO.getEnv "REPLAY_TOOL").getD "tools/ReplayView.lean"
  let mut tot := (0, 0, 0)
  let mut corrupted := false
  for m in listed do
    let r ← IO.Process.output { cmd := "lean", args := #["--run", tool, "one", m.toString] ++
      (match corrupt with | some n => #["--corrupt", n] | none => #[]) }
    let mut last := (0, 0, 0)
    let mut ok := false
    for l in r.stdout.splitOn "\n" do
      if l == "" then continue
      if l.startsWith "REPLAY-CORRUPT replaced" then corrupted := true
      match (l.splitOn " ").map (·.splitOn "=") with
      | [["REPLAY-ONE-OK"], ["constants", a], ["duplicates", b], ["skipped", c], ["ms", _]] =>
        last := (a.toNat!, b.toNat!, c.toNat!); ok := true
      | _ => IO.println l
    if r.exitCode != 0 || !ok then
      if (r.stdout.splitOn "REPLAY-FAIL").length == 1 then
        IO.println s!"REPLAY-FAIL module={m} exit code {r.exitCode}: {(r.stderr.replace "\n" " | ").take 500}"
      return 1
    tot := (tot.1 + last.1, tot.2.1 + last.2.1, tot.2.2 + last.2.2)
    (← IO.getStdout).flush
  if corrupt.isSome && !corrupted then
    return ← fail "REPLAY-CORRUPT the named theorem is not in the listed modules"
  IO.println s!"REPLAY-OK replayed_modules={listed.size} constants={tot.1} duplicates={tot.2.1} skipped={tot.2.2} ms={(← IO.monoMsNow) - t0}"
  return 0

/-- Is the exported constant `p` the private constant `q`, or an axiom that stands for it? -/
def standsFor (p q : ConstantInfo) : Bool :=
  p == q || match p, q with
    | .axiomInfo a, .thmInfo _ | .axiomInfo a, .defnInfo _ | .axiomInfo a, .opaqueInfo _ =>
      a.name == q.name && a.levelParams == q.levelParams && a.type == q.type && a.isUnsafe == (q.isUnsafe || q.isPartial)
    | _, _ => false

unsafe def interface (planFile : String) (corrupt : Option Name) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let (base, listed) ← readPlan planFile
  let mut nm := 0
  let mut same := 0
  let mut hidden := 0
  let mut corrupted := false
  for m in base ++ listed do
    let parts ← try partsOf m catch e => return ← fail s!"REPLAY-FAIL interface {e}"
    let pub := parts[0]!
    let priv := parts.back!
    nm := nm + 1
    if parts.size == 1 then
      same := same + pub.constants.size
      continue
    -- Both parts must name the same imports: the view is built from one, the constants come from the other.
    if (pub.imports.map toString) != (priv.imports.map toString) then
      return ← fail s!"REPLAY-FAIL {m}: the parts have different imports"
    let mp : Std.HashMap Name ConstantInfo := Std.HashMap.ofList (priv.constNames.zip priv.constants).toList
    for n in pub.constNames, c in pub.constants do
      let mut c := c
      if corrupt == some n then
        corrupted := true
        IO.println s!"REPLAY-CORRUPT replaced the exported type of {n}"
        c := .axiomInfo { name := n, levelParams := c.levelParams, type := .const ``True [], isUnsafe := false }
      let some q := mp[n]? | return ← fail s!"REPLAY-FAIL interface {m}: {n} is exported but not in the private part"
      if n != c.name || !standsFor c q then
        return ← fail s!"REPLAY-FAIL interface {m}: the exported {n} is not the constant of the private part"
      if (c matches .axiomInfo _) && !(q matches .axiomInfo _) then hidden := hidden + 1 else same := same + 1
  if corrupt.isSome && !corrupted then return ← fail "REPLAY-CORRUPT the named constant is not exported"
  IO.println s!"REPLAY-INTERFACE-OK modules={nm} identical={same} standing_for={hidden} ms={(← IO.monoMsNow) - t0}"
  return 0

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  match args with
  | ["plan", s, p] => plan s p
  | ["decls", p] => decls p
  | ["replay", p] => replaySet p none
  | ["replay", p, "--corrupt", n] => replaySet p (some n)
  | ["one", m] => replayOne m.toName none
  | ["one", m, "--corrupt", n] => replayOne m.toName (some n.toName)
  | ["interface", p] => interface p none
  | ["interface", p, "--corrupt", n] => interface p (some n.toName)
  | _ => fail "usage: ReplayView.lean plan SETFILE PLANFILE | decls PLANFILE | replay|interface PLANFILE [--corrupt NAME]"
