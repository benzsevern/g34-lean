module

public import HodgeLean.Foundations.Motives.CorrespondenceSingularFieldNaturality
public import HodgeLean.Foundations.Motives.CorrespondenceSingularCupComparisonInverse
public import HodgeLean.Adapters.AbelianHomPullbackDefs

@[expose] public section

/-! # Identifying the actual correspondence pullback with canonical sheaf inverse image
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

/-- The actual singular pullback used by correspondences is the canonical constant-sheaf inverse-image map. -/
theorem homPullback_eq_sheafPullback {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) (n : ℕ) (a : HQ Y n) :
    homPullback f n a =
      HodgeLean.Topology.RationalSheafComparison.sheafPullback
        (TopCat.ofHom (Point.continuousMap f)) n a := by
  have hx := singularToFieldCohomology_cupComparison X n (homPullback f n a)
  have hu : cupComparison X n (homPullback f n a) =
      AlgebraicTopology.Singular.cohomologyMap ℚ n (TopCat.ofHom (Point.continuousMap f))
        (cupComparison Y n a) := by
    simp [homPullback]
  have hp := singularToFieldCohomology_pullback f n (cupComparison Y n a)
  rw [hu] at hx
  rw [singularToFieldCohomology_cupComparison] at hp
  exact hx.symm.trans hp

end HodgeLean.Foundations.Motives
