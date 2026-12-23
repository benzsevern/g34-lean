module

public import HodgeLean.Foundations.Motives.CorrespondenceGrading

@[expose] public section

/-! # Dimensions and the upper bound for Chow grading
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

theorem correspondence_product_dimension (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY : ℕ) (hX : TopologicalSpace.dim X.left = nX)
    (hY : TopologicalSpace.dim Y.left = nY) :
    TopologicalSpace.dim (gagam_product X Y).left = nX + nY := by
  letI : SmoothOfRelativeDimension nX X.hom := by rw [← hX]; infer_instance
  letI : SmoothOfRelativeDimension nY Y.hom := by rw [← hY]; infer_instance
  letI : SmoothOfRelativeDimension (nY + nX) (gagam_product X Y).hom := by
    dsimp [gagam_product]
    infer_instance
  rw [SmoothOfRelativeDimension.dim_eq (gagam_product X Y).hom (nY + nX), Nat.add_comm]

theorem codimCycle_eq_zero_above_dimension (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] (n p : ℕ)
    (hX : TopologicalSpace.dim X.left = n) (hp : n < p)
    (c : AlgebraicCycle X.left ℚ) (hc : c ∈ a3i_codimCycles X.left ℚ p) : c = 0 := by
  ext x
  change c x = 0
  by_contra hx
  have h := height_add_coheight_eq_dimension X x
  have hle : (p : ℕ∞) ≤ n := by
    rw [← hX, ← h, ← hc x hx]
    exact le_add_of_nonneg_left (zero_le : (0 : ℕ∞) ≤ Order.height x)
  have : p ≤ n := by exact_mod_cast hle
  omega

theorem chowPiece_eq_zero_above_dimension (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (n p : ℕ)
    (hX : TopologicalSpace.dim X.left = n) (hp : n < p)
    (a : a3i_ChowTotal X.left) (ha : a ∈ chowPiece X.left (p : ℤ)) : a = 0 := by
  classical
  simp only [chowPiece, Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast] at ha
  obtain ⟨c, hc, rfl⟩ := AddSubgroup.mem_map.mp ha
  rw [codimCycle_eq_zero_above_dimension X n p hX hp c hc, map_zero]

end HodgeLean.Foundations.Motives
