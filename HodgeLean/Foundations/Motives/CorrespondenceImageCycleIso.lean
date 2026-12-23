module

public import HodgeLean.Foundations.Motives.CorrespondenceFundamentalCycleModels
public import HodgeLean.Adapters.IntersectionProductScaf
public import HodgeLean.Adapters.CycleClassPullbackSpan

@[expose] public section

/-! # Image cycles under isomorphisms of ambient schemes
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open HodgeLean.Adapters HodgeLean.Foundations HodgeLean.RealDefs
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

/-- Pulling an image cycle back along an ambient isomorphism recovers the
original image cycle with every generic multiplicity unchanged. -/
theorem imageCycle_flatPullback_iso
    {S T : Over (Spec ↧ℂ)}
    [LocallyOfFiniteType S.hom] [QuasiCompact S.hom]
    [LocallyOfFiniteType T.hom] [QuasiCompact T.hom]
    {K : Scheme.{0}} (r : S ⟶ T) [IsIso r.left]
    (g : K ⟶ S.left) [IsClosedImmersion g]
    (hS : IsNoetherian S.left) (hT : IsNoetherian T.left) :
    ccm3_flatPullback r.left (a3b3_imageCycle (g ≫ r.left) hT) =
      a3b3_imageCycle g hS := by
  have hs : IsPullback g (𝟙 K) r.left (g ≫ r.left) :=
    IsPullback.of_vert_isIso ⟨by simp only [Category.id_comp]⟩
  have hk := (a3b2_ker_of_isPullback hs).1
  rw [imageCycle_eq_fundCycle, imageCycle_eq_fundCycle,
    ← a2g_fundCycle_ker (g ≫ r.left), ← a2g_fundCycle_ker g,
    IntersectionProductScaf_flatPullback_fundCycle r, ← hk]

/-- Image-cycle realization transports along an ambient isomorphism by
the literal cohomological pullback in the component's codimension. -/
theorem imageCycle_realization_iso
    {S T : Over (Spec ↧ℂ)}
    [IsIntegral S.left] [Smooth S.hom] [IsProjective S.hom]
    [IsIntegral T.left] [Smooth T.hom] [IsProjective T.hom]
    {K : Scheme.{0}} (r : S ⟶ T) [IsIso r.left]
    (g : K ⟶ S.left) [IsClosedImmersion g]
    (hS : IsNoetherian S.left) (hT : IsNoetherian T.left) (p : ℕ)
    (hp : ∀ x, a3b3_imageCycle (g ≫ r.left) hT x ≠ 0 → Order.coheight x = (p : ℕ∞)) :
    homPullback r (2 * p) (ccm3_cycleClass T p (a3b3_imageCycle (g ≫ r.left) hT)) =
      ccm3_cycleClass S p (a3b3_imageCycle g hS) := by
  exact (ccm6_homPullback_cycleClass r p _ hp).trans
    (congrArg (ccm3_cycleClass S p) (imageCycle_flatPullback_iso r g hS hT))

end HodgeLean.Foundations.Motives
