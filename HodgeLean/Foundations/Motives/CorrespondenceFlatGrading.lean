module

public import HodgeLean.Foundations.Motives.CorrespondenceDefs

@[expose] public section

/-! # Codimension of flat inverse-image cycles
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000

/-- Flat inverse image preserves the codimension of a pure cycle.
Source: Fulton, Intersection Theory, second edition, §1.7. -/
theorem flatPullback_mem_codimCycles {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [Flat f.left] (p : ℕ)
    (a : AlgebraicCycle Y.left ℚ) (ha : a ∈ a3i_codimCycles Y.left ℚ p) :
    ccm3_flatPullback f.left a ∈ a3i_codimCycles X.left ℚ p := by
  intro x hx
  rw [a3i_flatPullback_apply f a x] at hx
  exact ccm3_flatPullbackPrime_codimension f p (f.left x)
    (ha _ (left_ne_zero_of_mul hx)) x (right_ne_zero_of_mul hx)

/-- The total quotient of a flat inverse image of a pure cycle has the same grading. -/
theorem flatPullback_cycleQuotient_mem_piece {X Y : Over (Spec ↧ℂ)}
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (f : X ⟶ Y) [Flat f.left] (p : ℕ)
    (a : AlgebraicCycle Y.left ℚ) (ha : a ∈ a3i_codimCycles Y.left ℚ p) :
    cycleQuotient X.left (ccm3_flatPullback f.left a) ∈ chowPiece X.left (p : ℤ) := by
  simp only [chowPiece, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast]
  exact ⟨_, flatPullback_mem_codimCycles f p a ha, rfl⟩

end HodgeLean.Foundations.Motives
