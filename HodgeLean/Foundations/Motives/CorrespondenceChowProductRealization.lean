module

public import HodgeLean.Foundations.Motives.CorrespondenceRealizationLinear
public import HodgeLean.Foundations.Motives.CorrespondenceMultiplicationEndpoints
public import HodgeLean.Foundations.Motives.CorrespondenceIntersectionAssembly
public import HodgeLean.Foundations.Motives.CorrespondenceIntersectionGrading

@[expose] public section

/-! # Actual smooth pullback realization for normalized product trace
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- Graded prerequisite `chow_multiplication_realization` for correspondence actions and composition.
Source: Fulton §§8.3, 19.1. -/
theorem chow_product_realization (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n p q : ℕ) (hX : TopologicalSpace.dim X.left = n) (hpq : p + q ≤ n)
    (a b : a3i_ChowTotal X.left)
    (ha : a ∈ chowPiece X.left (p : ℤ)) (hb : b ∈ chowPiece X.left (q : ℤ)) :
    a3i_chowMul X.left a b ∈ chowPiece X.left ((p + q : ℕ) : ℤ) ∧
    realize X (p + q) (a3i_chowMul X.left a b) =
      (cupProductOf X).cup (by omega) (realize X p a) (realize X q b) := by
  constructor
  · exact chowMul_mem_piece X p q a b ha hb
  · by_cases hp0 : p = 0
    · subst p
      exact chowMul_realize_zero_left_indexed X q (0 + q)
        (Nat.zero_add q).symm (by omega) a b ha
    · by_cases hq0 : q = 0
      · subst q
        simpa only [Nat.add_zero, Nat.mul_zero] using
          chowMul_realize_zero_right X p a b hb
      · exact chowMul_realize_from_prime_intersection X p q a b ha hb

end HodgeLean.Foundations.Motives
