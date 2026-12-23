module
-- shake: keep-all

public import HodgeLean.Papers.G34.Assembly.Prop46MilneAction
public import HodgeLean.Foundations.Program.G34Native.FactorActionTransport
public import HodgeLean.Foundations.Program.G34Native.CurveFactorAlgebraic

/-! # The head action of Milne's group preserves `W.Vs` (h46 unit HF-4.3)

For `u` in Milne's group `g32p_lefschetz` of the actual marked Jacobian, the transported action
`act s u 0` on the degree-one cohomology of the Prym head preserves the `i√3`-eigenspace `W.Vs` of
the fibre's Weil operator.

Route: `W.J` is the pullback of an algebraic endomorphism `f` of the head
(`CurveFactorData.quadratic_algebraic`, HF-4.2); `u` commutes with the pullback of
`proj ≫ f ≫ inc ∈ End(J)` (the `g32p_lefschetz` clause), and this pullback, divided by the common
degree, is intertwined with that of `f` by the projection pullback (`inc ≫ proj = 𝟙 ^ N`). HF-4.1(b)
(`factorAction_commute_of_intertwine`) then gives that `act s u 0` commutes with `W.Jc`, so it
preserves each eigenspace. No idempotent `e'`, no `U`-equivariance of the selected head projection
and no `paperU` statement is used. The choice in `factorAction` is never unfolded.

Implication from HF-3, HF-4.1 and HF-4.2. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.Program
open HodgeLean.Papers
open scoped CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Program.G34Native

open HodgeLean.Papers.G34

local notation "P₀" => markedPrintedGeometricPrymFamily.toPrymFamily

namespace Prop46.HeadStable

open Prop46.MilneLower Prop46.MilneAction

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The head action commutes with the pullback of every algebraic endomorphism of the head.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2, "π^* is U-equivariant"
(checked against source); `factorAction_commute_of_intertwine`. -/
public theorem act_zero_commute_end (s : PrintedCoverIndex)
    {u : Module.End ℂ (ℂ ⊗[ℚ] HQ (MarkedOccurrenceData.jac s).X 1)}
    (hu : u ∈ g32p_lefschetz (MarkedOccurrenceData.jac s).X (markedMilneData s).pol)
    (f : AbelianEnd (factor s 0).X) :
    act s u 0 ∘ₗ (homPullback f.hom 1).baseChange ℂ =
      (homPullback f.hom 1).baseChange ℂ ∘ₗ act s u 0 := by
  have hd : (milneScale s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (milneScale_pos s).ne'
  have hic := MarkedCoupledTail.factorAction_inc_comp_proj (factorInc s 0) (factorProjHom s 0)
    (milneScale s) (factor_retract s 0)
  have hcomm := hu.2.1 ((factorProjHom s 0).hom ≫ f.hom ≫ (factorInc s 0).hom) inferInstance
  refine MarkedCoupledTail.factorAction_commute_of_intertwine (markedMilneData s).pol
    (factorInc s 0) (factorProjHom s 0) (milneScale s) (milneScale_pos s) (factor_retract s 0)
    ((milneScale s : ℂ)⁻¹ • (homPullback ((factorProjHom s 0).hom ≫ f.hom ≫
      (factorInc s 0).hom) 1).baseChange ℂ)
    ((homPullback f.hom 1).baseChange ℂ) ?_ hu ?_
  · rw [spec_homPullback_comp, spec_homPullback_comp, LinearMap.baseChange_comp,
      LinearMap.baseChange_comp, LinearMap.smul_comp, LinearMap.comp_assoc, LinearMap.comp_assoc,
      hic, LinearMap.comp_smul, LinearMap.comp_smul, LinearMap.comp_id, smul_smul,
      inv_mul_cancel₀ hd, one_smul]
  · rw [LinearMap.comp_smul, LinearMap.smul_comp, hcomm]

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- HF-4.3 (head stability): for `u` in Milne's group of the actual marked Jacobian, the
transported head action `act s u 0` preserves the `i√3`-eigenspace `W.Vs` of the fibre's Weil
operator.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 1 (`U` acts on `V_s`) and
Step 2 (checked against source); `CurveFactorData.quadratic_algebraic`,
`factorAction_commute_of_intertwine`, `Module.End.mapsTo_genEigenspace_of_comm`. -/
public theorem head_stable (s : PrintedCoverIndex) :
    ∀ u ∈ g32p_lefschetz (MarkedOccurrenceData.jac s).X (markedMilneData s).pol,
      ∀ x ∈ ((P₀).fiber s).W.Vs, act s u 0 x ∈ ((P₀).fiber s).W.Vs := by
  intro u hu x hx
  obtain ⟨f, hf⟩ := (markedPrintedGeometricPrymFamily.factor s).quadratic_algebraic
    (markedPrintedGeometricPrymFamily.cover s)
  have hJ : ((P₀).fiber s).W.Jc = (homPullback f.hom 1).baseChange ℂ := by
    rw [hf]
    rfl
  have hc : Commute ((P₀).fiber s).W.Jc (act s u 0) := by
    rw [hJ]
    exact (act_zero_commute_end s hu f).symm
  exact Module.End.mapsTo_genEigenspace_of_comm hc _ 1 hx

/-- The head action retyped on the degree-one cohomology of the fibre `(P₀).fiber s`, so that
submodules of the fibre such as `W.Vs` carry their own instances under restriction.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2 (checked against source). -/
@[expose] public def headAct (s : PrintedCoverIndex)
    (u : Module.End ℂ (ℂ ⊗[ℚ] HQ (MarkedOccurrenceData.jac s).X 1)) :
    Module.End ℂ (ℂ ⊗[ℚ] HQ ((P₀).fiber s).X 1) :=
  act s u 0

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- HF-4.3 for the retyped head action `headAct`.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 1 and Step 2 (checked against
source); `head_stable`. -/
public theorem headAct_stable (s : PrintedCoverIndex)
    {u : Module.End ℂ (ℂ ⊗[ℚ] HQ (MarkedOccurrenceData.jac s).X 1)}
    (hu : u ∈ g32p_lefschetz (MarkedOccurrenceData.jac s).X (markedMilneData s).pol) :
    ∀ x ∈ ((P₀).fiber s).W.Vs, headAct s u x ∈ ((P₀).fiber s).W.Vs :=
  head_stable s u hu

end Prop46.HeadStable

#print axioms Prop46.HeadStable.act_zero_commute_end
#print axioms Prop46.HeadStable.head_stable
#print axioms Prop46.HeadStable.headAct_stable

end HodgeLean.Foundations.Program.G34Native
