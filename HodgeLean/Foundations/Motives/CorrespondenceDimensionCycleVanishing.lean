module

public import HodgeLean.Foundations.Motives.CorrespondenceDimensions

@[expose] public section

/-! # Dimension-cycle vanishing above the actual ambient dimension
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- The original dimension grading has no cycles above the ambient dimension. -/
theorem dimensionCycle_eq_zero_above_dimension (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] (n k : ℕ)
    (hX : TopologicalSpace.dim X.left = n) (hk : n < k)
    (c : AlgebraicCycle X.left ℚ) (hc : c ∈ a2_dimCycles X.left ℚ k) : c = 0 := by
  ext x
  change c x = 0
  by_contra hx
  have h := height_add_coheight_eq_dimension X x
  have hle : (k : ℕ∞) ≤ n := by
    rw [← hX, ← h, ← hc x hx]
    exact le_add_of_nonneg_right (zero_le : (0 : ℕ∞) ≤ Order.coheight x)
  have : k ≤ n := by exact_mod_cast hle
  omega

end HodgeLean.Foundations.Motives
