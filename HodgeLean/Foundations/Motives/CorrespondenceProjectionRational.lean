module

public import HodgeLean.Foundations.Motives.CorrespondenceProjectionCycles
public import HodgeLean.Foundations.Motives.CorrespondenceClosedBaseChange
public import HodgeLean.Foundations.Library.Analytic.AnalytificationChowProjective

@[expose] public section

/-! # Projection inverse images of rational-equivalence generators
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations.Curves
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- Projection inverse image preserves a principal cycle supported on any closed subvariety.
Source: Fulton, Intersection Theory, second edition, Proposition 1.7. -/
theorem projection_principalCycle_ratAll (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [LocallyOfFiniteType Y.hom] [IsProjective Y.hom]
    (w : Y.left) (φ : (cycleComponent Y.left w).functionField) :
    ccm3_flatPullback (a2g_fst Y X) (a2_principalCycle Y.left ℚ w φ) ∈
      a3i_ratAll (gagam_product Y X).left := by
  let W := a2r_component Y w
  let i : W ⟶ Y := Over.homMk (cycleComponentι Y.left w) rfl
  let i' : gagam_product W X ⟶ gagam_product Y X := a2g_prodMap i X
  let g' : gagam_product W X ⟶ W := CartesianMonoidalCategory.fst W X
  let g : gagam_product Y X ⟶ Y := CartesianMonoidalCategory.fst Y X
  haveI : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion (cycleComponentι Y.left w))
  have hs : IsPullback i'.left g'.left g.left i.left := (a2g_isPullback_prodMap (Z := X) i).flip
  haveI : IsClosedImmersion i'.left := MorphismProperty.of_isPullback hs.flip
    (inferInstance : IsClosedImmersion i.left)
  haveI : Flat g.left := by
    change Flat (Limits.pullback.fst Y.hom X.hom)
    infer_instance
  haveI : IsProjective W.hom := by
    change IsProjective (cycleComponentι Y.left w ≫ Y.hom)
    exact HodgeLean.Foundations.Analytic.AnalytificationChow_isProjective_comp_of_isClosedImmersion _ _
  have he := closed_flat_base_change_cycles i' g' g i hs
    ((principalDivisor W.left φ : AlgebraicCycle W.left ℤ).mapRange
      (Int.cast : ℤ → ℚ) Int.cast_zero)
  unfold a2_principalCycle
  change ccm3_flatPullback g.left
      ((a1p_pushforward i.left (principalDivisor W.left φ : AlgebraicCycle W.left ℤ)).mapRange
        (Int.cast : ℤ → ℚ) Int.cast_zero) ∈ a3i_ratAll (gagam_product Y X).left
  rw [← a2r_pushforward_mapRange_intCast i.left, he]
  exact a3o_pushforward_ratAll i' _ (projection_principalDivisor_ratAll X W φ)

/-- Projection inverse image preserves total rational equivalence. -/
theorem projection_ratAll (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (a : AlgebraicCycle Y.left ℚ) (ha : a ∈ a3i_ratAll Y.left) :
    ccm3_flatPullback (a2g_fst Y X) a ∈ a3i_ratAll (gagam_product Y X).left := by
  apply (flatPullback_ratAll_iff_principal (X := gagam_product Y X) (Y := Y)
    (CartesianMonoidalCategory.fst Y X)).mpr ?_ a ha
  intro k w φ hw hφ
  exact projection_principalCycle_ratAll X Y w φ

end HodgeLean.Foundations.Motives
