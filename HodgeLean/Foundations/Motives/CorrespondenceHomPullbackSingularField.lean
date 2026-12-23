module

public import HodgeLean.Foundations.Motives.CorrespondenceSingularCupComparisonInverse
public import HodgeLean.Adapters.AbelianHomPullbackDefs

@[expose] public section

/-! # Actual pullback and the inverse rational singular comparison
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- Actual pullback commutes with the original singular-to-field comparison,
using the inverse identity of the normalized cup comparison. -/
theorem homPullback_singularToFieldCohomology {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) (n : ℕ) (v : Cohomology ℚ (TopCat.of (ComplexPoint Y)) n) :
    homPullback f n (singularToFieldCohomology ℚ Y n v) =
      singularToFieldCohomology ℚ X n
        (cohomologyMap ℚ n (TopCat.ofHom (Point.continuousMap f)) v) := by
  obtain ⟨a, rfl⟩ := (cupComparison Y n).surjective v
  rw [singularToFieldCohomology_cupComparison]
  have h := singularToFieldCohomology_cupComparison X n (homPullback f n a)
  have he : cupComparison X n (homPullback f n a) =
      cohomologyMap ℚ n (TopCat.ofHom (Point.continuousMap f)) (cupComparison Y n a) := by
    simp only [homPullback, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
  rw [he] at h
  exact h.symm

#print axioms homPullback_singularToFieldCohomology
end HodgeLean.Foundations.Motives
