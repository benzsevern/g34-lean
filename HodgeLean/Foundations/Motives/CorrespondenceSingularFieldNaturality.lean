module

public import HodgeLean.Foundations.Motives.CorrespondenceSingularComparisonNaturality
public import HodgeLean.Foundations.Motives.CorrespondenceSingularHypercohomologyInverse
public import HodgeLean.Foundations.Motives.CorrespondenceConstantPullbackComparison

@[expose] public section

/-! # Naturality of the original rational singular-to-field comparison
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Foundations
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The original rational singular-to-field comparison commutes with canonical constant-sheaf pullback. -/
theorem singularToFieldCohomology_pullback {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsIntegral Y.left] [Smooth Y.hom]
    (f : X ⟶ Y) (n : ℕ)
    (v : AlgebraicTopology.Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y)) n) :
    singularToFieldCohomology ℚ X n
        (AlgebraicTopology.Singular.cohomologyMap ℚ n (TopCat.ofHom (Point.continuousMap f)) v) =
      HodgeLean.Topology.RationalSheafComparison.sheafPullback (TopCat.ofHom (Point.continuousMap f)) n
        (singularToFieldCohomology ℚ Y n v) := by
  let β := HodgeLean.Adapters.singularToSheafHypercohomology Y ℚ n v
  have hsing := singularToSheafHypercohomology_inverseImage f n v
  have hinv := fieldHypercohomologySingular_symm_inverseImage f (n : ℤ) β
  have hconst := constantInverseImage_eq_sheafPullback f n
    ((fieldHypercohomologySingularCochainAddEquiv ℚ Y (n : ℤ)).symm β)
  have h1 := congrArg (fun γ => hypercohomologyAddEquivConstantCohomology ℚ X n
    ((fieldHypercohomologySingularCochainAddEquiv ℚ X (n : ℤ)).symm γ)) hsing.symm
  have h2 := congrArg (hypercohomologyAddEquivConstantCohomology ℚ X n) hinv
  exact h1.trans (h2.trans hconst)

end HodgeLean.Foundations.Motives
