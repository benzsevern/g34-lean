module

public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalAbsoluteProductSlant
public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalTopChainEvaluation
public import HodgeLean.Foundations.Motives.CorrespondenceAbsoluteSlantCup

@[expose] public section

/-! # Original trace normalization of actual absolute slant on top-factor cups
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular AlgebraicTopology.Simplicial
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Actual canonical absolute slant on an original top-first-factor projection
cup has exactly the retained original trace coefficient.
Source: Hatcher, Algebraic Topology, §§3.2 and 3.3, slant and trace normalization. -/
theorem canonicalAbsoluteProductSlantPositive_projection_cup
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (hX : TopologicalSpace.dim X.left = n) (hn : 0 < n)
    (Y : TopCat.{0}) (q : ℕ) (a : HQ X (2 * n)) (b : Cohomology ℚ Y (q + 1)) :
    canonicalAbsoluteProductSlantPositive X n hX hn Y q
      (cup (TopCat.of (ComplexPoint X × Y)) rfl
        (cohomologyMap ℚ (2 * n) (productFirst (TopCat.of (ComplexPoint X)) Y)
          (cupComparison X (2 * n) a))
        (cohomologyMap ℚ (q + 1) (productSecond (TopCat.of (ComplexPoint X)) Y) b)) =
      trace X n a • b := by
  obtain ⟨φ, hφ⟩ := cohomologyClass_surjective (R := ℚ)
    (TopCat.of (ComplexPoint X)) (2 * n) (cupComparison X (2 * n) a)
  obtain ⟨ψ, rfl⟩ := cohomologyClass_surjective (R := ℚ) Y (q + 1) b
  unfold canonicalAbsoluteProductSlantPositive
  rw [← hφ, absoluteSlantPositive_projection_cup,
    canonicalTopCycleChain_cocycle_evaluation, hφ, LinearEquiv.symm_apply_apply]

end HodgeLean.Foundations.Motives
