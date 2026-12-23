module

public import HodgeLean.Foundations.Motives.CorrespondenceGrading
public import HodgeLean.Foundations.Motives.CorrespondenceDescent

@[expose] public section

/-! # Proper pushforward and the Chow grading
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

theorem dimensionCycles_le_codimCycles (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] (n p : ℕ)
    (hX : TopologicalSpace.dim X.left = n) (hp : p ≤ n) :
    a2_dimCycles X.left ℚ (n - p) ≤ a3i_codimCycles X.left ℚ p := by
  intro c hc x hx
  have h := height_add_coheight_eq_dimension X x
  rw [hc x hx, hX] at h
  have hn : (n : ℕ∞) = (n - p : ℕ) + (p : ℕ) := by
    norm_cast
    omega
  rw [hn] at h
  exact WithTop.add_left_cancel (ENat.natCast_ne_top (n - p)) h

theorem push_mem_piece (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY p q : ℕ) (hX : TopologicalSpace.dim X.left = nX)
    (hY : TopologicalSpace.dim Y.left = nY) (hp : p ≤ nX) (hq : q ≤ nY)
    (hd : p + nY = q + nX) (f : X ⟶ Y) [IsProper f.left]
    (a : a3i_ChowTotal X.left) (ha : a ∈ chowPiece X.left (p : ℤ)) :
    push X Y f a ∈ chowPiece Y.left (q : ℤ) := by
  classical
  simp only [chowPiece, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast] at ha ⊢
  obtain ⟨c, hc, rfl⟩ := AddSubgroup.mem_map.mp ha
  rw [push_cycleQuotient f c]
  refine AddSubgroup.mem_map.mpr ⟨a1p_pushforward f.left c, ?_, rfl⟩
  apply dimensionCycles_le_codimCycles Y nY q hY hq
  have hdim := a2_pushforward_mem_dimCycles f ℚ (nX - p) c
    (codimCycles_le_dimensionCycles X nX p hX hp hc)
  have heq : nX - p = nY - q := by omega
  rwa [heq] at hdim

end HodgeLean.Foundations.Motives
