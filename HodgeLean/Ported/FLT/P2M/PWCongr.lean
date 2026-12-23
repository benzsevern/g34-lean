/-
HodgeLean helper for the FLT port (port leg PW, lane g34-paperM-pw); written for this repository, not ported.

`pw_exact_congr e` finishes a Thm wrapper exactly as `p2m_exact_reverting e` does (`HodgeLean.Ported.FLT.P2M.Util`),
with one difference in the proof term it builds. Lean abstracts the proofs nested in a theorem statement into
auxiliary theorems (`T._proof_<n>`), so a wrapper's statement and its `solution`'s type can differ only in which
auxiliary proof constant sits at a proof-irrelevant position. The kernel then has to compare the two in place, and at
some positions (proof arguments of `pullback.lift` inside implicit arguments of `Iso.trans`/`Iso.app`) that comparison
times out. When the two types differ only that way, this tactic proves the statement as
`Eq.mp (congrArg F (proof_irrel _ _)) e`, where `F` abstracts the auxiliary constant, so each kernel step is a beta
reduction or a check of the two auxiliary statements against each other. Otherwise it fails. The statement is untouched.

`pw_congr_exact e` is the same transport inside a proof: it finishes the current goal with `e` when the goal and the
type of `e` differ only in auxiliary proof constants (used where a ported proof chains two such wrappers).
-/

module

public meta import Lean

@[expose] public section

/-- Whether a constant is an auxiliary proof made by `abstractNestedProofs` (last component `_proof_<n>`). -/
private meta def PWCongr.isAux : Lean.Expr → Bool
  | .const (.str _ s) _ => s.startsWith "_proof_"
  | _ => false

/-- Walk two types in parallel. Succeeds when they differ only in applications of two different auxiliary proof
constants to identical arguments, and returns those constant pairs (goal side, term side); otherwise returns the first
differing pair. -/
private meta partial def PWCongr.collect (a b : Lean.Expr) (acc : Array (Lean.Expr × Lean.Expr)) :
    Except (Lean.Expr × Lean.Expr) (Array (Lean.Expr × Lean.Expr)) :=
  if a == b then .ok acc else
  match a, b with
  | .mdata _ x, _ => PWCongr.collect x b acc
  | _, .mdata _ y => PWCongr.collect a y acc
  | .forallE _ t x _, .forallE _ u y _ => do PWCongr.collect x y (← PWCongr.collect t u acc)
  | .lam _ t x _, .lam _ u y _ => do PWCongr.collect x y (← PWCongr.collect t u acc)
  | .letE _ t v x _, .letE _ u w y _ => do
      PWCongr.collect x y (← PWCongr.collect v w (← PWCongr.collect t u acc))
  | .proj _ i x, .proj _ j y => if i == j then PWCongr.collect x y acc else .error (a, b)
  | .const .., .const .. =>
      if PWCongr.isAux a && PWCongr.isAux b then
        .ok (if acc.contains (a, b) then acc else acc.push (a, b))
      else .error (a, b)
  | .app .., .app .. =>
      let fa := a.getAppFn
      let fb := b.getAppFn
      let xa := a.getAppArgs
      let xb := b.getAppArgs
      if xa.size != xb.size then .error (a, b)
      else if fa != fb && PWCongr.isAux fa && PWCongr.isAux fb && xa == xb then
        .ok (if acc.contains (fa, fb) then acc else acc.push (fa, fb))
      else if fa != fb && (fa.isConst || fb.isConst) then .error (a, b)
      else Id.run do
        let mut r := PWCongr.collect fa fb acc
        for i in [0:xa.size] do
          match r with
          | .error p => return .error p
          | .ok acc => r := PWCongr.collect xa[i]! xb[i]! acc
        return r
  | _, _ => .error (a, b)

open Lean Meta in
/-- Turn `v : T` into a proof of `tgt` when `tgt` and `T` differ only in auxiliary proof constants:
`Eq.mp (congrArg F (proof_irrel _ _)) v`, one step per constant pair. -/
private meta def PWCongr.transport (tag : String) (tgt v : Expr) : MetaM Expr := do
  let ty ← instantiateMVars (← inferType v)
  match PWCongr.collect tgt ty #[] with
  | .error (a, b) =>
    throwError "{tag}: the goal and the term's type differ outside auxiliary proofs, first at\n  goal: {a}\n  term: {b}"
  | .ok pairs =>
    let mut cur := v
    let mut curTy := ty
    for (ca, cb) in pairs do
      let A ← inferType ca
      unless ← isProp A do throwError "{tag}: {ca} is not a proof"
      let F ← withLocalDeclD `q A fun q => do
        mkLambdaFVars #[q] (curTy.replace fun x => if x == cb then some q else none)
      let newTy := curTy.replace fun x => if x == cb then some ca else none
      let pi := mkApp3 (mkConst ``proof_irrel) A cb ca
      let h := mkApp6 (mkConst ``congrArg [levelZero, levelOne]) A (mkSort levelZero) cb ca F pi
      cur := mkApp4 (mkConst ``Eq.mp [levelZero]) curTy newTy h cur
      curTy := newTy
    unless curTy == tgt do
      throwError "{tag}: after the swaps the types still differ"
    return cur

open Lean Elab Tactic Meta in
/-- `pw_exact_congr e`: like `p2m_exact_reverting e`, but when the statement and the type of `e` differ only in
auxiliary proof constants (proof-irrelevant positions), the proof is assembled as
`Eq.mp (congrArg F (proof_irrel _ _)) e` so the kernel never compares the two proof terms in place. -/
elab "pw_exact_congr " e:term : tactic => do
  let g ← getMainGoal
  let lctx := (← g.getDecl).lctx
  let fvars := lctx.foldl (init := #[]) fun acc d =>
    if d.isImplementationDetail then acc else acc.push d.fvarId
  let (_, g') ← g.revert fvars (preserveOrder := true) (clearAuxDeclsInsteadOfRevert := true)
  g'.withContext do
    let tgt ← instantiateMVars (← g'.getType)
    let v ← Term.withSynthesize <| Term.elabTerm e none
    let v ← instantiateMVars v
    if v.hasExprMVar then throwError "pw_exact_congr: unassigned metavariables remain"
    g'.assign (← PWCongr.transport "pw_exact_congr" tgt v)
  replaceMainGoal []

open Lean Elab Tactic Meta in
/-- `pw_congr_exact e`: close the current goal with `e` (elaborated without an expected type) when the goal and the
type of `e` differ only in auxiliary proof constants, through the same `Eq.mp (congrArg F (proof_irrel _ _))`
transport. -/
elab "pw_congr_exact " e:term : tactic => do
  let g ← getMainGoal
  g.withContext do
    let tgt ← instantiateMVars (← g.getType)
    let v ← Term.withSynthesize <| Term.elabTerm e none
    let v ← instantiateMVars v
    if v.hasExprMVar then throwError "pw_congr_exact: unassigned metavariables remain"
    g.assign (← PWCongr.transport "pw_congr_exact" tgt v)
  replaceMainGoal []
