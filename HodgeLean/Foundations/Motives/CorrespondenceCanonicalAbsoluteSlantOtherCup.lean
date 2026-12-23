module

public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalAbsoluteProductSlant
public import HodgeLean.Foundations.Motives.CorrespondenceAbsoluteSlantOtherCup

@[expose] public section

/-! # Actual canonical absolute slant on every other first-factor degree
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Actual canonical absolute slant annihilates original ordered projection
cups in every other first-factor degree.
Source: Hatcher, Algebraic Topology, §§3.2 and 3.3, slant and fundamental class. -/
theorem canonicalAbsoluteProductSlantPositive_projection_cup_other
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (hX : TopologicalSpace.dim X.left = n) (hn : 0 < n)
    (Y : TopCat.{0}) (q r s : ℕ) (h : r + s = 2 * n + (q + 1)) (hr : r ≠ 2 * n)
    (a : Cohomology ℚ (TopCat.of (ComplexPoint X)) r) (b : Cohomology ℚ Y s) :
    canonicalAbsoluteProductSlantPositive X n hX hn Y q
      (cup (TopCat.of (ComplexPoint X × Y)) h
        (cohomologyMap ℚ r (productFirst (TopCat.of (ComplexPoint X)) Y) a)
        (cohomologyMap ℚ s (productSecond (TopCat.of (ComplexPoint X)) Y) b)) = 0 :=
  absoluteSlantPositive_projection_cup_other (TopCat.of (ComplexPoint X)) Y (2 * n) q
    ⟨n, by omega⟩ (by omega) (canonicalTopCycleChain X n hX)
    (canonicalTopCycleChain_boundary X n hX) r s h hr a b

end HodgeLean.Foundations.Motives
