module

public import HodgeLean.Foundations.Motives.CorrespondenceProductSupportComparisonPair

@[expose] public section

/-! # Original relative representatives under the actual product comparison
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Actual support-pair pullback retains the original absolute class under
the actual product singular comparison.
Source: Serre, GAGA, §2; Hatcher, Algebraic Topology, §3.1. -/
theorem productSupportComparisonPair_absolute (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (S : Set (ComplexPoint (gagam_product X Y))) (n : ℕ)
    (β : RelativeCohomology ℚ
      (TopPair.ofSubset (X := TopCat.of (ComplexPoint (gagam_product X Y))) Sᶜ) n)
    (c : HQ (gagam_product X Y) n)
    (hβ : relativeCohomologyToAbsolute ℚ
      (TopPair.ofSubset (X := TopCat.of (ComplexPoint (gagam_product X Y))) Sᶜ) n β =
        cupComparison (gagam_product X Y) n c) :
    relativeCohomologyToAbsolute ℚ
      (TopPair.ofSubset (X := TopCat.of (ComplexPoint X × ComplexPoint Y))
        ((complexPointProdHomeomorph X Y) '' S)ᶜ) n
      (relativeCohomologyMap ℚ n (productSupportComparisonPair X Y S) β) =
      productSingularComparison X Y n c := by
  rw [relativeCohomologyToAbsolute_map, hβ]
  rfl

end HodgeLean.Foundations.Motives
