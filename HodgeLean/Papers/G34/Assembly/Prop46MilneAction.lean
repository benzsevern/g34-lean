module
-- shake: keep-all

public import HodgeLean.Papers.G34.Assembly.Prop46MilneLowerDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedCoupledTailDefs
import HodgeLean.Foundations.Library.Abelian.OrderedProductMaps
import HodgeLean.Papers.G32.G32ContractionMaps

/-! # The per-factor Milne action on the coupled product (h46 unit HF-3)

For the explicit Milne package `markedMilneData s`, each factor of the coupled product (the Prym
head at coordinate `0`, the ordered complementary quotients after it) carries the section and the
rescaled projection selected in `Prop46Milne`, which retract with the common denominator
`milneScale s`. Along these retractions `factorAction` transports an element `u` of Milne's group
`g32p_lefschetz` of the actual marked Jacobian to an endomorphism `act s u j` of each factor's
degree-one cohomology.

* `lower s` (from `Prop46MilneLowerDefs`, shared with HF-1) pulls a family of factor classes back
  along the rescaled projections, coordinate by coordinate, into `H¹(J)^(r+1)`;
* `heq s`: for `u ∈ g32p_lefschetz`, the diagonal action of `u` after `lower s` equals `lower s`
  after the product of the factor actions.

Scope: `factorAction` is a choice; nothing about `act s u j` beyond the intertwining is claimed
(its weights on eigenspaces are HF-4). Implication from `factorAction_intertwines` and the
retractions `milneHead_spec`, `milneTail_spec`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.Program
open HodgeLean.Papers
open scoped CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Program.G34Native

open HodgeLean.Papers.G34

local notation "P₀" => markedPrintedGeometricPrymFamily.toPrymFamily

namespace Prop46.MilneAction

open Prop46.MilneLower

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The rescaled head projection is a homomorphism.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2 (checked against source). -/
public theorem milneHeadProjScaled_isMonHom (s : PrintedCoverIndex) :
    IsMonHom (milneHeadProjScaled s) := by
  have := g32c_isMonHom_pow (𝟙 ((P₀).fiber s).X) (milneScale s / milneHeadDegree s)
  unfold milneHeadProjScaled
  infer_instance

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The rescaled tail projections are homomorphisms.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2 (checked against source). -/
public theorem milneTailProjScaled_isMonHom (s : PrintedCoverIndex)
    (j : Fin markedOrderedComplementCount) : IsMonHom (milneTailProjScaled s j) := by
  have := g32c_isMonHom_pow (𝟙 (markedComplementQuotient s j).Q.X)
    (milneScale s / milneTailDegree s j)
  unfold milneTailProjScaled
  infer_instance

/-- The selected sections of the factors into the actual marked Jacobian.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2, `ι_{Y'}` (checked against
source). -/
@[expose] public def factorInc (s : PrintedCoverIndex) :
    ∀ j, AbelianQuotient.Hom (factor s j) (MarkedOccurrenceData.jac s) :=
  Fin.cons (α := fun j => AbelianQuotient.Hom (factor s j) (MarkedOccurrenceData.jac s))
    (milneHeadInc s) fun j => milneTailInc s j

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- The rescaled projections onto the factors are homomorphisms.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2 (checked against source). -/
public theorem factorProj_isMonHom (s : PrintedCoverIndex)
    (j : Fin (markedOrderedComplementCount + 1)) : IsMonHom (factorProj s j) := by
  refine Fin.cases ?_ (fun k => ?_) j
  · exact milneHeadProjScaled_isMonHom s
  · exact milneTailProjScaled_isMonHom s k

/-- The rescaled projections onto the factors as homomorphisms of abelian varieties.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2, `π_{Y'}` at the common
denominator (checked against source). -/
@[expose] public def factorProjHom (s : PrintedCoverIndex)
    (j : Fin (markedOrderedComplementCount + 1)) :
    AbelianQuotient.Hom (MarkedOccurrenceData.jac s) (factor s j) :=
  ⟨factorProj s j, factorProj_isMonHom s j⟩

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- Every factor retracts through the actual marked Jacobian with the common denominator.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2, `π ∘ ι = [N₀]` (checked
against source); `g32c_comp_pow_retract`. -/
public theorem factor_retract (s : PrintedCoverIndex)
    (j : Fin (markedOrderedComplementCount + 1)) :
    (factorInc s j).hom ≫ factorProj s j = 𝟙 (factor s j).X ^ milneScale s := by
  refine Fin.cases ?_ (fun k => ?_) j
  · exact g32c_comp_pow_retract (milneHeadInc s).hom (milneHeadProj s).hom (milneHead_spec s).2
      (Dvd.intro _ rfl)
  · exact g32c_comp_pow_retract (milneTailInc s k).hom (markedComplementQuotient s k).map.hom
      (milneTail_spec s k).2
      (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ k)) _)

/-- The per-factor Milne action: `factorAction` along the section and rescaled projection of each
factor, the head at coordinate `0` and the ordered complementary quotients after it. Source: G34
v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2, "π^* is U-equivariant" (checked against
source); Milne, Duke Math. J. 96 (1999), §1 (citation not checked against the text). -/
@[expose] public def act (s : PrintedCoverIndex)
    (u : Module.End ℂ (ℂ ⊗[ℚ] HQ (MarkedOccurrenceData.jac s).X 1))
    (j : Fin (markedOrderedComplementCount + 1)) :
    Module.End ℂ (ℂ ⊗[ℚ] HQ (factor s j).X 1) :=
  MarkedCoupledTail.factorAction (markedMilneData s).pol (factorInc s j) (factorProjHom s j)
    (milneScale s) (milneScale_pos s) (factor_retract s j) u

/-- At coordinate `0` the action is `factorAction` along the head section and the rescaled head
projection.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2 (checked against source). -/
public theorem act_zero (s : PrintedCoverIndex)
    (u : Module.End ℂ (ℂ ⊗[ℚ] HQ (MarkedOccurrenceData.jac s).X 1)) :
    act s u 0 = MarkedCoupledTail.factorAction (markedMilneData s).pol (milneHeadInc s)
      ⟨milneHeadProjScaled s, milneHeadProjScaled_isMonHom s⟩ (milneScale s) (milneScale_pos s)
      (factor_retract s 0) u := rfl

/-- At coordinate `j + 1` the action is `factorAction` along the tail section and the rescaled
quotient map.
Source: G34 v1.5 (weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2 (checked against source). -/
public theorem act_succ (s : PrintedCoverIndex)
    (u : Module.End ℂ (ℂ ⊗[ℚ] HQ (MarkedOccurrenceData.jac s).X 1))
    (j : Fin markedOrderedComplementCount) :
    act s u j.succ = MarkedCoupledTail.factorAction (markedMilneData s).pol (milneTailInc s j)
      ⟨milneTailProjScaled s j, milneTailProjScaled_isMonHom s j⟩ (milneScale s)
      (milneScale_pos s) (factor_retract s j.succ) u := rfl

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- HF-3: for `u` in Milne's group of the actual marked Jacobian, the diagonal action of `u` after
`lower s` is `lower s` after the product of the per-factor actions `act s u`. Source: G34 v1.5
(weil-qsqrt3-v1.5), §4.2, Proposition 4.6, Step 2, "π^* is U-equivariant" (checked against source);
Milne, Duke Math. J. 96 (1999), §1 (citation not checked against the text);
`factorAction_intertwines`. -/
public theorem heq (s : PrintedCoverIndex) :
    ∀ u ∈ g32p_lefschetz (MarkedOccurrenceData.jac s).X (markedMilneData s).pol,
      g32p_diag (MarkedOccurrenceData.jac s).X u (markedOrderedComplementCount + 1) ∘ₗ lower s =
        lower s ∘ₗ LinearMap.pi (fun j => act s u j ∘ₗ LinearMap.proj j) := by
  intro u hu
  refine LinearMap.ext fun v => funext fun j => ?_
  exact DFunLike.congr_fun (MarkedCoupledTail.factorAction_intertwines (markedMilneData s).pol
    (factorInc s j) (factorProjHom s j) (milneScale s) (milneScale_pos s) (factor_retract s j) u hu)
    (v j)

end Prop46.MilneAction

#print axioms Prop46.MilneAction.factorProj_isMonHom
#print axioms Prop46.MilneAction.factor_retract
#print axioms Prop46.MilneAction.act
#print axioms Prop46.MilneAction.heq

end HodgeLean.Foundations.Program.G34Native
