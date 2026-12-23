module

public import HodgeLean.Foundations.Motives.CorrespondenceAbsoluteSlantDegreeZero
public import HodgeLean.Foundations.Motives.CorrespondenceCanonicalTopChainEvaluation

@[expose] public section

/-! # Canonical absolute slant in output degree zero
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Singular
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Slant with the actual trace-normalized canonical top cycle in output degree zero.
Source: Hatcher, Algebraic Topology, §§3.2 and 3.3, slant and fundamental class. -/
def canonicalAbsoluteProductSlantZero (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (hX : TopologicalSpace.dim X.left = n) (hn : 0 < n)
    (Y : TopCat.{0}) :
    Cohomology ℚ (TopCat.of (ComplexPoint X × Y)) (2 * n + 0) →ₗ[ℚ]
      Cohomology ℚ Y 0 :=
  absoluteSlantDegreeZero (TopCat.of (ComplexPoint X)) Y (2 * n)
    ⟨n, by omega⟩ (by omega) (canonicalTopCycleChain X n hX)
    (canonicalTopCycleChain_boundary X n hX)

/-- Actual canonical absolute slant on an original top-first-factor projection
cup has exactly the retained original trace coefficient.
Source: Hatcher, Algebraic Topology, §§3.2 and 3.3, slant and trace normalization. -/
theorem canonicalAbsoluteProductSlantZero_projection_cup
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (hX : TopologicalSpace.dim X.left = n) (hn : 0 < n)
    (Y : TopCat.{0}) (a : HQ X (2 * n)) (b : Cohomology ℚ Y 0) :
    canonicalAbsoluteProductSlantZero X n hX hn Y
      (cup (TopCat.of (ComplexPoint X × Y)) rfl
        (cohomologyMap ℚ (2 * n) (productFirst (TopCat.of (ComplexPoint X)) Y)
          (cupComparison X (2 * n) a))
        (cohomologyMap ℚ 0 (productSecond (TopCat.of (ComplexPoint X)) Y) b)) =
      trace X n a • b := by
  obtain ⟨φ, hφ⟩ := cohomologyClass_surjective (R := ℚ)
    (TopCat.of (ComplexPoint X)) (2 * n) (cupComparison X (2 * n) a)
  obtain ⟨ψ, rfl⟩ := cohomologyClass_surjective (R := ℚ) Y 0 b
  unfold canonicalAbsoluteProductSlantZero
  rw [← hφ, absoluteSlantDegreeZero_projection_cup,
    canonicalTopCycleChain_cocycle_evaluation, hφ, LinearEquiv.symm_apply_apply]

/-- Actual canonical absolute slant annihilates original ordered projection
cups in every other first-factor degree.
Source: Hatcher, Algebraic Topology, §§3.2 and 3.3, slant and fundamental class. -/
theorem canonicalAbsoluteProductSlantZero_projection_cup_other
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (hX : TopologicalSpace.dim X.left = n) (hn : 0 < n)
    (Y : TopCat.{0}) (r s : ℕ) (h : r + s = 2 * n + 0) (hr : r ≠ 2 * n)
    (a : Cohomology ℚ (TopCat.of (ComplexPoint X)) r) (b : Cohomology ℚ Y s) :
    canonicalAbsoluteProductSlantZero X n hX hn Y
      (cup (TopCat.of (ComplexPoint X × Y)) h
        (cohomologyMap ℚ r (productFirst (TopCat.of (ComplexPoint X)) Y) a)
        (cohomologyMap ℚ s (productSecond (TopCat.of (ComplexPoint X)) Y) b)) = 0 :=
  absoluteSlantDegreeZero_projection_cup_other (TopCat.of (ComplexPoint X)) Y (2 * n)
    ⟨n, by omega⟩ (by omega) (canonicalTopCycleChain X n hX)
    (canonicalTopCycleChain_boundary X n hX) r s h hr a b

end HodgeLean.Foundations.Motives
