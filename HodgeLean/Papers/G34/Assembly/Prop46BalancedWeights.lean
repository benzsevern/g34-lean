module
-- shake: keep-all

public import HodgeLean.Papers.G34.Assembly.Prop46HeadDet
public import HodgeLean.Papers.G34.Assembly.Prop46HeadBalance
public import HodgeLean.Papers.G34.Assembly.Prop46TailWeights
public import HodgeLean.Papers.G34.Assembly.Prop46WeightsDefs
public import HodgeLean.Papers.G34.G34DeterminantWeights
public import HodgeLean.Papers.G34Family

/-! # Balanced weights of Milne's group (h46 unit HF-4.11)

`Prop46.balancedWeights : ∀ s, Prop46.BalancedWeights s` (HF-4.0) at the flipped signed frame, from
the head determinant (HF-4.7c, `Prop46.head_det`, `W.Vs` carries the conjugate `σ̄` of the printed
constituent `σ`), the conjugate balance (HF-4.10, `Prop46.headDet_balance_conj`) and the tail
weights (HF-4.8, `Prop46.tailWeight`, exponent `t_j = -sign (weight j)`):

* `Prop46.headVs_finrank`: `finrank ℂ W.Vs = 8` at every actual fibre, from the Weil-type clause
  and the Hodge numbers `(4, 4)` of the Prym family (`g34h_fiber_polarized`, `g34h_h10_eq_four`).
* `Prop46.headWedge`: the transported head action scales every top wedge of `W.Vs` by the
  determinant of its restriction (`exteriorAlgebra_map_ιMulti_of_mapsTo`).
* `Prop46.conjRep_admissible`: the conjugate member of the printed pair is an admissible `τ` for
  `Prop46.head_det` (simple, conjugate printed character).
* `Prop46.balancedWeights`: with `α := det(u_0 | W.Vs)` and
  `β j := det(u | E_{χ_j^{-sign (weight j)}})`, units because `β j ≠ 0`
  (`Prop46.tailDet_conj_ne_zero`), balanced by `headDet_balance_conj`.

The pre-flip version paired the σ-line helper `Prop46.headDet_balance` with the old tail exponent; it
no longer typechecks against the flipped `Prop46.tailWeight` and is replaced here (frame-flip note,
l.55-60).

Scope: implication from HF-4.3, HF-4.7c, HF-4.8 and HF-4.10, with `σ` and its non-self-duality from
`Prop46SignedIdentity`.
DEPARTS: paper Step 1, l.298, computes the `U`-character of `Γ`, and Step 2, l.300-304, passes to
`π^*Γ` and uses `S(J(C)) ⊆ U`; here invariance is tested under Milne's group `S(J)` directly from
head and tail determinant weights (`Prop46.balancedWeights`, HF-4.11; `coupledClass_fixed` and
`MarkedCoupledTail.coupledModel_fixed`, HF-5), and `U` itself is never formed. -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.Program
open HodgeLean.Papers
open scoped CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Program.G34Native

open HodgeLean.Papers.G34 MarkedSupplierProjectors

local notation "P₀" => markedPrintedGeometricPrymFamily.toPrymFamily
set_option quotPrecheck false in
local notation "row(" j ")" => (markedOrderedComplementEquiv j).1
set_option quotPrecheck false in
local notation "order(" j ")" => (OrderedSupplierRank.chart (row(j))).m

namespace Prop46

attribute [local instance] Classical.decEq Fintype.ofFinite

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The head line `W.Vs` of every actual fibre has dimension `8`: Weil type gives
`2 · dim (W.Vs ∩ H^{1,0}) = dim W.Vs`, and `dim (W.Vs ∩ H^{1,0}) = 4`. Source: G34 v1.5
(weil-qsqrt3-v1.5), Lemma 9.1 (`A_σ(C)` is an abelian eightfold of Weil type for `K` with Hodge
numbers `(4,4)`), citation not checked against the text; `g34h_fiber_polarized`, `g34h_h10_eq_four`.
-/
public theorem headVs_finrank (s : PrintedCoverIndex) :
    letI := (torusCohomology_cupProductOf ((P₀).fiber s).X).finite
    Module.finrank ℂ ((P₀).fiber s).W.Vs = 8 := by
  letI := (torusCohomology_cupProductOf ((P₀).fiber s).X).finite
  have h1 : 2 * g32h_h10 ((P₀).fiber s) = Module.finrank ℂ ((P₀).fiber s).W.Vs :=
    (g34h_fiber_polarized P₀ s).isWeilType
  rw [← h1, (g34h_h10_eq_four P₀ s).1]

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- For `u` in Milne's group, the transported head action scales every top wedge of `W.Vs` by
the determinant of its restriction to `W.Vs`.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 1 (`U` acts on the top class of
`V_s` by a character), TeX line 298 (checked against source);
`exteriorAlgebra_map_ιMulti_of_mapsTo`, `headVs_finrank`. -/
public theorem headWedge (s : PrintedCoverIndex)
    {u : Module.End ℂ (ℂ ⊗[ℚ] HQ (MarkedOccurrenceData.jac s).X 1)}
    (hu : u ∈ g32p_lefschetz (MarkedOccurrenceData.jac s).X (markedMilneData s).pol) :
    letI := (torusCohomology_cupProductOf ((P₀).fiber s).X).finite
    ∀ a : Fin 8 → ((P₀).fiber s).W.Vs,
      ExteriorAlgebra.map (HeadStable.headAct s u)
          (ExteriorAlgebra.map ((P₀).fiber s).W.Vs.subtype (exteriorPower.ιMulti ℂ 8 a)) =
        LinearMap.det ((HeadStable.headAct s u).restrict (HeadStable.headAct_stable s hu)) •
          ExteriorAlgebra.map ((P₀).fiber s).W.Vs.subtype (exteriorPower.ιMulti ℂ 8 a) := by
  letI := (torusCohomology_cupProductOf ((P₀).fiber s).X).finite
  intro a
  exact G34DeterminantWeights.exteriorAlgebra_map_ιMulti_of_mapsTo _ (headVs_finrank s) _
    (HeadStable.headAct_stable s hu) a

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The conjugate member of the printed pair is simple and has the conjugate printed character, so
it is an admissible `τ` for HF-4.7c's head determinant `Prop46.head_det`.
Source: `simpleCharacterRep_character`, `occurringPairConjugateRep`. -/
public theorem conjRep_admissible (s : PrintedCoverIndex)
    (σ : OccurringCharacterIndex (markedJacobianRep s))
    (hσ : σ.val.val = (FDRep.of printedRepresentation).character)
    (hs : occurringCharacterConjugate (markedJacobianRep s) (milneForm s) (milneForm_spec s).1
      (fun g x y => milneForm_deck_invariant s g x y) σ ≠ σ) :
    Simple (occurringPairConjugateRep (markedJacobianRep s) (milneForm s) (milneForm_spec s).1
        (fun g x y => milneForm_deck_invariant s g x y) σ ⟨σ, hs, Or.inl rfl⟩) ∧
      ∀ g, (occurringPairConjugateRep (markedJacobianRep s) (milneForm s) (milneForm_spec s).1
        (fun g x y => milneForm_deck_invariant s g x y) σ ⟨σ, hs, Or.inl rfl⟩).character g =
        star ((FDRep.of printedRepresentation).character g) := by
  refine ⟨?_, fun g => ?_⟩
  · unfold occurringPairConjugateRep
    infer_instance
  · unfold occurringPairConjugateRep
    rw [simpleCharacterRep_character]
    show star (σ.val.val g) = _
    rw [hσ]

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- **HF-4.11. Balanced weights of Milne's group** at every actual cover: for `u` in Milne's group
the head weight `α := det(u_0 | W.Vs)` and the tail weights
`β j := det(u | E_{χ_j^{t_j}})`, `t_j = -sign (weight j)`, are units with `α = ∏ j, β j`; the head
action scales the top wedges of `W.Vs` by `α` and the `j`-th tail action scales the wedge of the
canonical signed frame by `(β j)⁻¹`.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, proof (`t_i = sign n_i` for a line of
character `Σ n_i a(χ_i)`, TeX line 288) and Step 1 (`e_σ = ∏ det(u | V_{j,t_j})`, the top classes
scale by `e_σ` and `det(u | V_{j,t_j})⁻¹`, TeX line 298), and the proof of Corollary 4.7
(`det M_σ ⊕ det M_σ̄`, characters `± e_σ`, TeX line 318) of
weil-qsqrt3-v1.5.tex (checked against source); `Prop46.head_det`,
`Prop46.headDet_balance_conj`, `Prop46.tailWeight`, `Prop46.tailDet_conj_ne_zero`. -/
public theorem balancedWeights : ∀ s, BalancedWeights s := by
  intro s
  have hex := Prop46SignedIdentity.printedIndex_exists s (markedJacobianRep s) (fun _ => rfl)
  obtain ⟨σ, hσ⟩ := hex
  have hs := Prop46SignedIdentity.printedIndex_not_selfDual (markedJacobianRep s) (milneForm s)
    (milneForm_spec s).1 (fun g x y => milneForm_deck_invariant s g x y) σ hσ
  have hτ := conjRep_admissible s σ hσ hs
  intro u hu
  have hbal := (head_det s u hu _ hτ.1 hτ.2).trans (headDet_balance_conj s σ hσ hs hu)
  have hd := fun j => tailDet_conj_ne_zero s j hu
  have ha : LinearMap.det ((HeadStable.headAct s u).restrict (HeadStable.headAct_stable s hu)) ≠
      0 := by
    rw [hbal]
    exact Finset.prod_ne_zero_iff.2 fun j _ => hd j
  refine ⟨Units.mk0 _ ha, fun j => Units.mk0 _ (hd j), ?_, fun a => headWedge s hu a,
    fun j => tailWeight s j hu⟩
  refine Units.ext ?_
  rw [Units.val_mk0, Units.coe_prod]
  simp only [Units.val_mk0]
  exact hbal

/-- The statement at `printedCoverBase`. -/
example : BalancedWeights printedCoverBase := balancedWeights printedCoverBase

end Prop46

#print axioms Prop46.headVs_finrank
#print axioms Prop46.headWedge
#print axioms Prop46.conjRep_admissible
#print axioms Prop46.balancedWeights

end HodgeLean.Foundations.Program.G34Native
