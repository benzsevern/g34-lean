module

public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalAbsoluteProductSlant
public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalSupportedProductTrace

@[expose] public section

/-! # Actual supported product trace retains original absolute slant
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual trace on a specified target support forgets to the actual
canonical absolute slant of the original product class.
Source: Hatcher, Algebraic Topology, §§3.1 and 3.2, relative slant products. -/
theorem canonicalSupportedProductTracePositive_toAbsolute (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (hX : TopologicalSpace.dim X.left = n) (hn : 0 < n)
    (Y : TopCat.{0}) (T : Set (ComplexPoint X × Y)) (S : Set Y)
    (hTS : ∀ a ∈ T, a.2 ∈ S) (q : ℕ)
    (β : RelativeCohomology ℚ
      (TopPair.ofSubset (X := TopCat.of (ComplexPoint X × Y)) Tᶜ) (2 * n + (q + 1))) :
    relativeCohomologyToAbsolute ℚ (TopPair.ofSubset (X := Y) Sᶜ) (q + 1)
        (canonicalSupportedProductTracePositive X n hX hn Y T S hTS q β) =
      canonicalAbsoluteProductSlantPositive X n hX hn Y q
        (relativeCohomologyToAbsolute ℚ
          (TopPair.ofSubset (X := TopCat.of (ComplexPoint X × Y)) Tᶜ) (2 * n + (q + 1)) β) := by
  let f := productSupportEnlargement (TopCat.of (ComplexPoint X)) Y T S hTS
  have h := canonicalRelativeProductTracePositive_toAbsolute X n hX hn
    (TopPair.ofSubset (X := Y) Sᶜ) q (relativeCohomologyMap ℚ (2 * n + (q + 1)) f β)
  have hf := relativeCohomologyToAbsolute_map ℚ f (2 * n + (q + 1)) β
  change _ = cohomologyMap ℚ (2 * n + (q + 1)) (𝟙 (TopCat.of (ComplexPoint X × Y)))
    (relativeCohomologyToAbsolute ℚ
      (TopPair.ofSubset (X := TopCat.of (ComplexPoint X × Y)) Tᶜ) (2 * n + (q + 1)) β) at hf
  rw [cohomologyMap_id, LinearMap.id_apply] at hf
  exact h.trans (congrArg (canonicalAbsoluteProductSlantPositive X n hX hn Y q) hf)

end HodgeLean.Foundations.Motives
