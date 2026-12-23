module

public import HodgeLean.Foundations.Motives.CorrespondenceImageCycleIso
public import HodgeLean.Adapters.AbelianHomPullback

@[expose] public section

/-! # Transport of actual image-cycle classes by inverse ambient isomorphisms
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.Foundations HodgeLean.RealDefs
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- Inverse ambient pullback sends the original image-cycle class to the
image-cycle class on the isomorphic target, retaining all multiplicities. -/
theorem imageCycle_realization_iso_inverse
    {S T : Over (Spec ↧ℂ)}
    [IsIntegral S.left] [Smooth S.hom] [IsProjective S.hom]
    [IsIntegral T.left] [Smooth T.hom] [IsProjective T.hom]
    {K : Scheme.{0}} (r : S ⟶ T) [IsIso r]
    (g : K ⟶ S.left) [IsClosedImmersion g]
    (hS : IsNoetherian S.left) (hT : IsNoetherian T.left) (p : ℕ)
    (hp : ∀ x, a3b3_imageCycle (g ≫ r.left) hT x ≠ 0 → Order.coheight x = (p : ℕ∞)) :
    homPullback (inv r) (2 * p) (ccm3_cycleClass S p (a3b3_imageCycle g hS)) =
      ccm3_cycleClass T p (a3b3_imageCycle (g ≫ r.left) hT) := by
  letI : IsIso r.left := by
    change IsIso ((Over.forget (Spec ↧ℂ)).map r)
    infer_instance
  have he := congrArg (homPullback (inv r) (2 * p))
    (imageCycle_realization_iso r g hS hT p hp)
  rw [← LinearMap.comp_apply, ← spec_homPullback_comp, IsIso.inv_hom_id,
    spec_homPullback_id, LinearMap.id_apply] at he
  exact he.symm

#print axioms imageCycle_realization_iso_inverse
end HodgeLean.Foundations.Motives
