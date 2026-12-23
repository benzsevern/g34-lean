module

public import HodgeLean.Foundations.Motives.CorrespondenceProductCohomology

@[expose] public section

/-! # Actual product HQ comparison with the literal topological product
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original cup comparison followed by the actual complex-point product
homeomorphism, retaining the specified total degree.
Source: Hatcher, Algebraic Topology, §3.2; Serre, GAGA, §2. -/
def productSingularComparison (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom] (n : ℕ) :
    HQ (gagam_product X Y) n ≃ₗ[ℚ]
      AlgebraicTopology.Singular.Cohomology ℚ
        (TopCat.of (ComplexPoint X × ComplexPoint Y)) n :=
  (cupComparison (gagam_product X Y) n).trans
    (Singular.cohomologyHomeomorphEquiv (complexPointProdHomeomorph X Y) n)

end HodgeLean.Foundations.Motives
