module

public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalRelativeProductTrace
public import HodgeLean.Foundations.Motives.CorrespondenceRelativeAbsoluteSlantComparison

@[expose] public section

/-! # Original canonical relative product trace through actual absolute slant
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Actual absolute product slant with a chain representing the original
trace-normalized canonical top homology class.
Source: Hatcher, Algebraic Topology, §§3.2 and 3.3, slant and fundamental class. -/
def canonicalAbsoluteProductSlantPositive (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (hX : TopologicalSpace.dim X.left = n) (hn : 0 < n)
    (Y : TopCat.{0}) (q : ℕ) :
    Cohomology ℚ (TopCat.of (ComplexPoint X × Y)) (2 * n + (q + 1)) →ₗ[ℚ]
      Cohomology ℚ Y (q + 1) :=
  absoluteSlantPositive (TopCat.of (ComplexPoint X)) Y (2 * n) q
    ⟨n, by omega⟩ (by omega) (canonicalTopCycleChain X n hX)
    (canonicalTopCycleChain_boundary X n hX)

/-- The original canonical relative product trace forgets support to the actual
canonical absolute slant on its original underlying product class.
Source: Hatcher, Algebraic Topology, §§3.1 and 3.2, relative slant products. -/
theorem canonicalRelativeProductTracePositive_toAbsolute (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (hX : TopologicalSpace.dim X.left = n) (hn : 0 < n)
    (P : TopPair.{0}) (q : ℕ)
    (β : RelativeCohomology ℚ (rightProductPair (TopCat.of (ComplexPoint X)) P)
      (2 * n + (q + 1))) :
    relativeCohomologyToAbsolute ℚ P (q + 1)
        (canonicalRelativeProductTracePositive X n hX hn P q β) =
      canonicalAbsoluteProductSlantPositive X n hX hn P.fst q
        (relativeCohomologyToAbsolute ℚ (rightProductPair (TopCat.of (ComplexPoint X)) P)
          (2 * n + (q + 1)) β) :=
  rightRelativeSlantPositive_toAbsolute (TopCat.of (ComplexPoint X)) P (2 * n) q
    ⟨n, by omega⟩ (by omega) (canonicalTopCycleChain X n hX)
    (canonicalTopCycleChain_boundary X n hX) β

end HodgeLean.Foundations.Motives
