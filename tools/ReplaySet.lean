/-
ReplaySet: kernel replay of a listed set of modules, using only the compiled files of their own import
closure.

  lean --run ReplaySet.lean plan   SETFILE PLANFILE          (SETFILE: one module name per line)
  lean --run ReplaySet.lean replay PLANFILE [--corrupt NAME]

`plan` loads the full import closure of the listed modules, checks the boundary between trusted and checked
modules, checks that no other module of the closure imports a listed one, and writes the plan: the modules to
load (L), then the listed modules in import order (S) with their constant count as seen in that environment.
`replay` loads the L modules from their compiled files and replays every constant of the S modules through
the kernel with `Lean.Environment.replay`, in order. The two steps are separate processes so that each
compiled file is mapped into memory once. A module that is only loaded in one run is replayed in another;
the runs together cover every checked module (see `check_coverage.py`).

A constant is taken from the most private compiled part of its module (`.olean.private` when present), as
`leanchecker` does. `--corrupt NAME` is the negative control: before replay, the value of theorem NAME is
replaced by the value of a theorem of another type, and the run must then fail.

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
  let mut envCount : Std.HashMap Name Nat := {}
  for (n, _) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? n then
      let mn := order[idx.toNat]!
      if inSet.contains mn then envCount := envCount.insert mn (envCount.getD mn 0 + 1)
  let loaded := order.filter (fun m => !inSet.contains m)
  let out := (loaded.map fun m => s!"L {m}") ++ (listed.map fun m => s!"S {m} {envCount.getD m 0}")
  IO.FS.writeFile planFile ("\n".intercalate out.toList ++ "\n")
  let nc := (loaded.filter fun m => checkedSet.contains m).size
  IO.println s!"REPLAY-PLAN-OK loaded={loaded.size} (of these {nc} checked in other runs) listed={listed.size}"
  return 0

unsafe def replaySet (planFile : String) (corrupt : Option Name) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let mut base : Array Name := #[]
  let mut listed : Array (Name × Nat) := #[]
  for l in (← IO.FS.readFile planFile).splitOn "\n" do
    match l.splitOn " " with
    | ["L", m] => base := base.push m.toName
    | ["S", m, c] => listed := listed.push (m.toName, c.toNat!)
    | [""] => pure ()
    | _ => return ← fail s!"REPLAY-PLAN-ERROR {l}"
  if listed.isEmpty then return ← fail "REPLAY-PLAN-ERROR no listed module"
  let baseEnv ← importModules (base.map fun m => { module := m }) {} 0 (loadExts := false)
  IO.println s!"REPLAY-BASE loaded in {(← IO.monoMsNow) - t0} ms; base modules={baseEnv.header.moduleNames.size}"
  if baseEnv.header.moduleNames.size != base.size then
    return ← fail s!"REPLAY-BOUNDARY-ERROR base environment has {baseEnv.header.moduleNames.size} modules, expected {base.size}"
  let mut kenv := baseEnv.toKernelEnv
  let mut total := 0
  let mut donor : Option Expr := none
  let mut corrupted := false
  for (m, ec) in listed do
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
    try
      kenv ← kenv.replay newConstants
    catch e =>
      let msg := (toString e).replace "\n" " | "
      IO.println s!"REPLAY-FAIL module={m} after {total} constants: {msg}"
      return 1
    total := total + newConstants.size
    -- Completeness: the module data's own constant count and the count in the planning environment.
    if newConstants.size != cs.size || newConstants.size < ec then
      IO.println s!"REPLAY-COUNT-MISMATCH {m} module_data={cs.size} loaded_env={ec} replayed={newConstants.size}"
      return 3
    IO.println s!"REPLAY-MODULE {m} replayed={newConstants.size} module_data={cs.size} loaded_env={ec} ms={(← IO.monoMsNow) - t1}"
    (← IO.getStdout).flush
  if corrupt.isSome && !corrupted then
    return ← fail "REPLAY-CORRUPT the named theorem is not in the listed modules"
  IO.println s!"REPLAY-OK replayed_modules={listed.size} constants={total} ms={(← IO.monoMsNow) - t0}"
  return 0

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  match args with
  | ["plan", s, p] => plan s p
  | ["replay", p] => replaySet p none
  | ["replay", p, "--corrupt", n] => replaySet p (some n.toName)
  | _ => fail "usage: ReplaySet.lean plan SETFILE PLANFILE | replay PLANFILE [--corrupt NAME]"
