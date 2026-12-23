module

public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalSlantTraceComparison
public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalSupportedTraceAbsolute

@[expose] public section

/-! # The specified supported slant lifts the original singular product trace
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual canonical supported slant retains the original singular
product trace, rather than only an unspecified absolute slant. -/
theorem canonicalSupportedProductTracePositive_toSingularProductTrace
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (hX : TopologicalSpace.dim X.left = n) (hn : 0 < n)
    (Y : TopCat.{0}) (T : Set (ComplexPoint X × Y)) (S : Set Y)
    (hTS : ∀ a ∈ T, a.2 ∈ S) (q : ℕ)
    (hfinite : ∀ i : ℕ, Module.Finite ℚ
      (Cohomology ℚ (TopCat.of (ComplexPoint X)) i))
    (β : RelativeCohomology ℚ
      (TopPair.ofSubset (X := TopCat.of (ComplexPoint X × Y)) Tᶜ) (2 * n + (q + 1))) :
    relativeCohomologyToAbsolute ℚ (TopPair.ofSubset (X := Y) Sᶜ) (q + 1)
        (canonicalSupportedProductTracePositive X n hX hn Y T S hTS q β) =
      singularProductTrace (TopCat.of (ComplexPoint X)) Y hfinite (2 * n) (q + 1)
        ((trace X n).comp (cupComparison X (2 * n)).symm.toLinearMap)
        (relativeCohomologyToAbsolute ℚ
          (TopPair.ofSubset (X := TopCat.of (ComplexPoint X × Y)) Tᶜ)
          (2 * n + (q + 1)) β) := by
  rw [canonicalSupportedProductTracePositive_toAbsolute]
  exact canonicalAbsoluteProductSlantPositive_eq_singularProductTrace X n hX hn Y q hfinite _

end HodgeLean.Foundations.Motives
