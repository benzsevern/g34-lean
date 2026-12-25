/-
ScanBuild: the axiom step of the kernel replay, and a count of the declarations that does not come from the replay. It reads
the compiled files of a whole build without the kernel: every part of every module in the import closure of ROOT.

  lean -c scan.c ScanBuild.lean && leanc -O2 -o scan scan.c && ./scan ROOT COUNTSFILE [TASKS]

Checks, each printed with its count and up to 20 exceptions:
  PARTS     each constant of the exported and of the server part is in the private part, equal to it or an axiom standing for it;
            the parts have the same imports; no part is missing
  IR        the `.ir` and `.ir.sig` files of every `module` file are there and hold no constants
  HEADERS   numParams, numIndices, isRec, constructor list and safety of every inductive type agree with its constructors and its
            recursor
  FLAGS     no constructor, recursor or inductive type is marked unsafe unless its whole block is
  NAMES     a name occurs in two modules only as a theorem with the same type and universe parameters
  AXIOMS    no checked module declares an axiom, and no constant of a checked module refers to an axiom other than propext,
            Classical.choice and Quot.sound, directly or through a constant of a trusted module that depends on one. This is read
            from the types and bodies in the files, not from the lists that the build stored for `#print axioms`.
  STORED    in every expression and universe level of every part, the stored range of loose variables and the stored flags for free
            variables, metavariables and universe parameters are those of a new computation. The kernel reads them instead of
            computing them, and `==` does not compare them. Stored hash values and depths are not looked at.
  SORTS     (information only) inductive types whose result sort is not written as a sort
The last line is SCAN-OK, with exit code 0, only if every list but the last is empty. Otherwise it is SCAN-FAIL, with exit code 1.
COUNTSFILE gets one line for each checked module: MOD, name, constants, fingerprint of the names (the same function as in
ReplayView.lean), constants by kind; and one line for each unsafe or partial constant: SKIP, module, reason, kind, name.
`check_coverage.py` compares the logs of the replay with it.
`trusted`, `isChecked` and `fingerprint` are those of ReplayView.lean; `standsFor` is written a second time on purpose.
-/
import Lean
open Lean

def trusted : List Name :=
  [`Init, `Std, `Lean, `Lake, `Mathlib, `Batteries, `Aesop, `Qq, `ProofWidgets, `Plausible, `ImportGraph,
   `LeanSearchClient, `Verso, `Cli, `MD4Lean, `SubVerso, `Illuminate, `LeanChecker, `LeanExport]

def isChecked (m : Name) : Bool := !(trusted.contains m.getRoot)

structure BMod where
  name : Name
  parts : Array ModuleData
  ir : Array ModuleData
  deriving Inhabited

def BMod.priv (m : BMod) : ModuleData := m.parts.back!

unsafe def load (n : Name) : IO BMod := do
  let f ← findOLean n
  -- Each file is opened once: a second copy cannot be mapped at its address and would be read into the heap.
  let mut fs := #[f]
  for l in [OLeanLevel.server, OLeanLevel.private] do
    if (← (l.adjustFileName f).pathExists) then fs := fs.push (l.adjustFileName f)
  let parts ← readModuleDataParts fs
  if parts.size != (if (parts[0]?.map (·.1.isModule)).getD false then 3 else 1) then throw <| IO.userError s!"{n}: {parts.size} parts"
  let mut ir := #[]
  if (← (f.withExtension "ir.sig").pathExists) then
    ir := (← readModuleDataParts #[f.withExtension "ir.sig", f.withExtension "ir"]).map (·.1)
  if ir.size != (if parts.size == 3 then 2 else 0) then throw <| IO.userError s!"{n}: {ir.size} .ir files"
  return { name := n, parts := parts.map (·.1), ir }

def fingerprint (names : Array Name) : String :=
  let s := (names.map toString).qsort (· < ·)
  s!"{s.size} {s.foldl (fun h x => mixHash h (hash x)) (7 : UInt64)}"

def kind : ConstantInfo → Nat
  | .axiomInfo _ => 0 | .defnInfo _ => 1 | .thmInfo _ => 2 | .opaqueInfo _ => 3
  | .quotInfo _ => 4 | .inductInfo _ => 5 | .ctorInfo _ => 6 | .recInfo _ => 7
def kinds := #["axiom", "def", "theorem", "opaque", "quot", "inductive", "constructor", "recursor"]

def standsFor (p q : ConstantInfo) : Bool :=
  p == q || (p matches .axiomInfo _) && kind q ≤ 3 && p.name == q.name && p.levelParams == q.levelParams && p.type == q.type
    && p.isUnsafe == (q.isUnsafe || q.isPartial)

partial def binders : Expr → Array Expr
  | .forallE _ d b _ => #[d] ++ binders b | .mdata _ e => binders e | _ => #[]
partial def result : Expr → Expr
  | .forallE _ _ b _ => result b | .mdata _ e => result e | e => e

def refs (ci : ConstantInfo) : Array Name :=
  ci.type.getUsedConstants ++ (match ci with
    | .defnInfo v => v.value.getUsedConstants | .thmInfo v => v.value.getUsedConstants | .opaqueInfo v => v.value.getUsedConstants
    | .recInfo v => v.rules.toArray.flatMap (·.rhs.getUsedConstants) | _ => #[])

abbrev Seen := Std.HashSet USize

/-- Does a stored value of the level `l`, or of a part of it, differ from a new computation? -/
def levelBad (l : Level) : Bool := match l with
  | .zero => l.hasMVar || l.hasParam
  | .succ a => levelBad a || l.hasMVar != a.hasMVar || l.hasParam != a.hasParam
  | .max a b | .imax a b => levelBad a || levelBad b || l.hasMVar != (a.hasMVar || b.hasMVar) || l.hasParam != (a.hasParam || b.hasParam)
  | .param _ => l.hasMVar || !l.hasParam
  | .mvar _ => !l.hasMVar || l.hasParam

/-- The same for an expression: the number of its parts, each counted once, whose stored values are wrong. -/
unsafe def exprBad (e : Expr) (st : Seen × Nat) : Seen × Nat :=
  let p := ptrAddrUnsafe e
  if st.1.contains p then st else
    let st := (st.1.insert p, st.2)
    let has (range : Nat) (fv mv lm lp : Bool) (st : Seen × Nat) : Seen × Nat :=
      if e.looseBVarRange == range && e.hasFVar == fv && e.hasExprMVar == mv && e.hasLevelMVar == lm && e.hasLevelParam == lp then st else (st.1, st.2 + 1)
    let of (a b : Expr) (r : Nat) := has r (a.hasFVar || b.hasFVar) (a.hasExprMVar || b.hasExprMVar) (a.hasLevelMVar || b.hasLevelMVar) (a.hasLevelParam || b.hasLevelParam)
    match e with
    | .bvar i => has (i + 1) false false false false st
    | .fvar _ => has 0 true false false false st
    | .mvar _ => has 0 false true false false st
    | .sort l => if levelBad l then (st.1, st.2 + 1) else has 0 false false l.hasMVar l.hasParam st
    | .const _ ls => if ls.any levelBad then (st.1, st.2 + 1) else has 0 false false (ls.any (·.hasMVar)) (ls.any (·.hasParam)) st
    | .app f a => of f a (max f.looseBVarRange a.looseBVarRange) (exprBad a (exprBad f st))
    | .lam _ t b _ | .forallE _ t b _ => of t b (max t.looseBVarRange (b.looseBVarRange - 1)) (exprBad b (exprBad t st))
    | .letE _ t v b _ => has (max (max t.looseBVarRange v.looseBVarRange) (b.looseBVarRange - 1)) (t.hasFVar || v.hasFVar || b.hasFVar)
        (t.hasExprMVar || v.hasExprMVar || b.hasExprMVar) (t.hasLevelMVar || v.hasLevelMVar || b.hasLevelMVar)
        (t.hasLevelParam || v.hasLevelParam || b.hasLevelParam) (exprBad b (exprBad v (exprBad t st)))
    | .lit (.natVal n) => if ptrAddrUnsafe n &&& 1 == 0 && n.log2 < 63 then (st.1, st.2 + 1) else has 0 false false false false st
    | .lit _ => has 0 false false false false st
    | .mdata _ b | .proj _ _ b => of b b b.looseBVarRange (exprBad b st)

unsafe def constBad (st : Seen × Nat) (ci : ConstantInfo) : Seen × Nat :=
  let st := exprBad ci.type st
  match ci with
  | .defnInfo v => exprBad v.value st | .thmInfo v => exprBad v.value st | .opaqueInfo v => exprBad v.value st
  | .recInfo v => v.rules.foldl (fun st r => exprBad r.rhs st) st | _ => st

structure Rep where
  stored : Array String := #[]
  parts : Array String := #[]
  ir : Array String := #[]
  headers : Array String := #[]
  flags : Array String := #[]
  sorts : Array String := #[]
  lines : Array String := #[]
  axioms : Array Name := #[]
  /-- constants, exported equal, exported standing for, ir files, inductive types -/
  counts : Array Nat := .replicate 5 0
  deriving Inhabited

abbrev CMap := Std.HashMap Name ConstantInfo
def CMap.ind? (h : CMap) (o : Name) : Option InductiveVal := match h[o]? with | some (ConstantInfo.inductInfo w) => some w | _ => none
def CMap.ctor? (h : CMap) (o : Name) : Option ConstructorVal := match h[o]? with | some (ConstantInfo.ctorInfo w) => some w | _ => none
def CMap.rec? (h : CMap) (o : Name) : Option RecursorVal := match h[o]? with | some (ConstantInfo.recInfo w) => some w | _ => none

unsafe def scanMod (m : BMod) : Rep := Id.run do
  let mut r : Rep := {}
  let p := m.priv
  let mp : CMap := (p.constNames.zip p.constants).foldl (fun h (n, c) => h.insert n c) (.emptyWithCapacity p.constants.size)
  if p.constNames.size != p.constants.size || mp.size != p.constants.size then r := { r with parts := r.parts.push s!"{m.name}: names repeated or missing" }
  for i in [0:m.parts.size - 1] do
    let q := m.parts[i]!
    if q.imports != p.imports || q.isModule != p.isModule then r := { r with parts := r.parts.push s!"{m.name}: part {i} has other imports" }
    for n in q.constNames, c in q.constants do
      match mp[n]? with
      | some d =>
        if n != c.name || !standsFor c d then r := { r with parts := r.parts.push s!"{m.name}: {n} in part {i} is not the private one" }
        else if i == 0 then r := { r with counts := r.counts.modify (if c == d then 1 else 2) (· + 1) }
      | none => r := { r with parts := r.parts.push s!"{m.name}: {n} in part {i} is not in the private part" }
  let st := m.parts.foldl (fun st q => q.constants.foldl constBad st) ({}, 0)
  if st.2 != 0 then r := { r with stored := #[s!"{m.name}: {st.2} expressions"] }
  for d in m.ir do
    r := { r with counts := r.counts.modify 3 (· + 1) }
    if d.constants.size + d.constNames.size != 0 then r := { r with ir := r.ir.push s!"{m.name}: {d.constNames}" }
  let mut byKind := Array.replicate 8 0
  for n in p.constNames, c in p.constants do
    byKind := byKind.modify (kind c) (· + 1)
    if n != c.name then r := { r with parts := r.parts.push s!"{m.name}: {n} names {c.name}" }
    if isChecked m.name && (c.isUnsafe || c.isPartial) then
      r := { r with lines := r.lines.push s!"SKIP {m.name} {if c.isUnsafe then "unsafe" else "partial"} {kinds[kind c]!} {n}" }
    match c with
    | .axiomInfo _ => r := { r with axioms := r.axioms.push n }
    | .inductInfo v =>
      let badH (s : String) := s!"{m.name}: {n} {s}"
      let block := v.all.filterMap mp.ind?
      if block.length != v.all.length then r := { r with headers := r.headers.push (badH "block") }
      let ctors := v.ctors.filterMap mp.ctor?
      let own := ctors.zipIdx.all fun (w, i) => w.induct == n && w.cidx == i && w.numParams == v.numParams && w.levelParams == v.levelParams
      if ctors.length != v.ctors.length || !own then r := { r with headers := r.headers.push (badH "constructors") }
      match mp.rec? (.str n "rec") with
      | some w =>
        if w.numParams != v.numParams || w.numIndices != v.numIndices then r := { r with headers := r.headers.push (badH s!"numParams/numIndices {v.numParams}/{v.numIndices}, recursor {w.numParams}/{w.numIndices}") }
        if w.isUnsafe != v.isUnsafe then r := { r with flags := r.flags.push (badH "recursor safety") }
      | none => r := { r with headers := r.headers.push (badH s!"no recursor{if v.isUnsafe then " (unsafe type)" else ""}") }
      if ctors.any (·.isUnsafe != v.isUnsafe) || block.any (·.isUnsafe != v.isUnsafe) then r := { r with flags := r.flags.push (badH "constructor or block safety") }
      let isRec := block.any fun w => w.ctors.any fun o => match mp[o]? with
        | some ci => (binders ci.type).any fun d => (d.find? fun e => e.isConst && v.all.contains e.constName!).isSome
        | none => false
      if isRec != v.isRec then r := { r with headers := r.headers.push (badH s!"isRec {v.isRec}") }
      if !(result v.type).isSort || (binders v.type).size != v.numParams + v.numIndices then r := { r with sorts := r.sorts.push (badH "") }
    | .ctorInfo v => if (mp.ind? v.induct).isNone then r := { r with headers := r.headers.push s!"{m.name}: {n} has no type" }
    | .recInfo v =>
      match v.all.head? >>= mp.ind? with
      | some w => if w.isUnsafe != v.isUnsafe then r := { r with flags := r.flags.push s!"{m.name}: {n} recursor safety" }
      | none => r := { r with headers := r.headers.push s!"{m.name}: {n} has no type" }
    | _ => pure ()
  r := { r with counts := (r.counts.modify 0 (· + p.constants.size)).modify 4 (· + byKind[5]!) }
  if isChecked m.name then
    r := { r with lines := r.lines.push s!"MOD {m.name} {fingerprint p.constNames} {" ".intercalate (byKind.toList.map toString)}" }
  return r

/-- Applies `g` to all modules in `k` tasks, keeping the order. -/
def par (ms : Array BMod) (k : Nat) (g : BMod → α) [Inhabited α] : IO (Array α) := do
  let ts ← (List.range k).mapM fun t => IO.asTask (prio := .dedicated) do
    let mut out := #[]
    for i in [0:ms.size] do if i % k == t then out := out.push (g ms[i]!)
    return out
  let mut rs := #[]
  for t in ts do rs := rs.push (← IO.ofExcept t.get)
  return (Array.range ms.size).map fun i => (rs[i % k]!)[i / k]!

/-- Prints at once, with the memory of the process that is not file-backed. -/
def say (s : String) : IO Unit := do
  IO.println s; (← IO.getStdout).flush
def mem : IO String := do
  return " ".intercalate <| ((← IO.FS.readFile "/proc/self/status").splitOn "\n").filter fun l => l.startsWith "RssAnon" || l.startsWith "RssFile"

def standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]

unsafe def main (args : List String) : IO UInt32 := do
  let root :: outFile :: rest := args | throw <| IO.userError "usage: scan ROOT OUTFILE [TASKS]"
  let k := (rest.head? >>= String.toNat?).getD 8
  initSearchPath (← findSysroot)
  let t0 ← IO.monoMsNow
  -- the import closure, over the imports of all parts
  let mut seen : NameSet := {}
  let mut todo := #[root.toName]
  let mut ms : Array BMod := #[]
  while !todo.isEmpty do
    let fresh := todo.foldl (fun (s, a) n => if s.contains n then (s, a) else (s.insert n, a.push n)) (seen, #[])
    seen := fresh.1
    let names := fresh.2
    let ts ← (List.range k).mapM fun t => IO.asTask (prio := .dedicated) do
      let mut out := #[]
      for i in [0:names.size] do if i % k == t then out := out.push (← load names[i]!)
      return out
    todo := #[]
    for t in ts do
      for m in (← IO.ofExcept t.get) do
        ms := ms.push m
        for d in m.parts ++ m.ir do for i in d.imports do if !seen.contains i.module then todo := todo.push i.module
  let nc := (ms.filter (isChecked ·.name)).size
  say s!"SCAN modules={ms.size} checked={nc} trusted={ms.size - nc} loaded in {(← IO.monoMsNow) - t0} ms {← mem}"
  let rs ← par ms k scanMod
  say s!"SCAN read in {(← IO.monoMsNow) - t0} ms {← mem}"
  let failed ← IO.mkRef (#[] : Array String)
  let show' (what : String) (xs : Array String) : IO Unit := do
    if !xs.isEmpty && !what.startsWith "SORTS" then failed.modify (·.push s!"{what} {xs.size}")
    say s!"SCAN-{what} exceptions={xs.size}"
    for x in xs.extract 0 20 do say s!"  {x.take 300}"
  let cnt (i : Nat) := rs.foldl (fun s r => s + r.counts[i]!) 0
  say s!"SCAN constants={cnt 0} exported_identical={cnt 1} exported_standing_for={cnt 2} ir_files={cnt 3} inductive_types={cnt 4}"
  for (side, want) in [("checked", true), ("trusted", false)] do
    let sel (g : Rep → Array String) := (ms.zip rs).flatMap fun (m, r) => if isChecked m.name == want then g r else #[]
    for (what, g) in [("PARTS", Rep.parts), ("IR", Rep.ir), ("HEADERS", Rep.headers), ("FLAGS", Rep.flags), ("STORED", Rep.stored), ("SORTS(information)", Rep.sorts)] do
      show' s!"{what} {side} modules:" (sel g)
  -- names in two modules
  let mut where' : Std.HashMap Name Nat := .emptyWithCapacity (cnt 0)
  let mut dup := 0; let mut clash := #[]; let mut dupChecked := 0
  for i in [0:ms.size] do
    let p := ms[i]!.priv
    for j in [0:p.constants.size] do
      let c := p.constants[j]!
      let (o, w) := where'.getThenInsertIfNew? c.name (i * 4194304 + j); where' := w
      if let some o := o then
        let d := (ms[o / 4194304]!.priv).constants[o % 4194304]!
        dup := dup + 1
        if isChecked ms[i]!.name || isChecked ms[o / 4194304]!.name then dupChecked := dupChecked + 1
        if !((c matches .thmInfo _) && (d matches .thmInfo _) && c.type == d.type && c.levelParams == d.levelParams) then
          clash := clash.push s!"{c.name} in {ms[o / 4194304]!.name} and {ms[i]!.name}"
  say s!"SCAN names={where'.size} repeated={dup} (in checked modules {dupChecked})"
  show' "NAMES" clash
  -- axioms
  for i in [0:ms.size] do if !rs[i]!.axioms.isEmpty then say s!"SCAN-AXIOM-DECL {ms[i]!.name}: {rs[i]!.axioms}"
  show' "AXIOMS declared in checked modules:" <| (ms.zip rs).flatMap fun (m, r) => if isChecked m.name then r.axioms.map fun a => s!"{m.name}: {a}" else #[]
  let mut bad : NameSet := rs.foldl (fun s r => r.axioms.foldl (fun s a => if standard.contains a then s else s.insert a) s) {}
  let mut size := 0
  let mut passes := 0
  let tm := ms.filter (!isChecked ·.name)
  while bad.size != size && passes < 25 do
    size := bad.size; passes := passes + 1
    let b := bad
    let hits ← par tm k fun m => m.priv.constants.filterMap fun c => if b.contains c.name || !(refs c).any b.contains then none else some c.name
    bad := hits.foldl (fun s h => h.foldl (·.insert ·) s) bad
  say s!"SCAN trusted constants that depend on a non-standard axiom: {bad.size} (passes {passes}, {if bad.size == size then "closed" else "NOT CLOSED"})"
  if bad.size != size then failed.modify (·.push "AXIOMS search not finished")
  let cm := ms.filter (isChecked ·.name)
  let b := bad
  let hits ← par cm k fun m => m.priv.constants.filterMap fun c =>
    match (refs c).find? b.contains with | some a => some s!"{m.name}: {c.name} refers to {a}{if c.isUnsafe || c.isPartial then " (skipped)" else ""}" | none => none
  show' "AXIOMS used by checked modules:" (hits.flatMap id)
  let use (a : Name) : IO Nat := return (← par cm k fun m => m.priv.constants.foldl (fun s c => if (refs c).contains a then s + 1 else s) 0).foldl (· + ·) 0
  if rest.length > 1 then for a in standard do say s!"SCAN constants of checked modules that name {a}: {← use a}"
  let lines := rs.flatMap (·.lines)
  IO.FS.writeFile outFile ("\n".intercalate lines.toList ++ "\n")
  let bad' ← failed.get
  if nc == 0 || !bad'.isEmpty then
    say s!"SCAN-FAIL checked={nc}; {"; ".intercalate bad'.toList}"
    return 1
  let decls := (ms.zip rs).foldl (fun s (m, r) => if isChecked m.name then s + r.counts[0]! else s) 0
  say s!"SCAN-OK modules={ms.size} checked={nc} declarations={decls} skipped={(lines.filter (·.startsWith "SKIP ")).size} axioms=propext,Classical.choice,Quot.sound ms={(← IO.monoMsNow) - t0}"
  return 0
