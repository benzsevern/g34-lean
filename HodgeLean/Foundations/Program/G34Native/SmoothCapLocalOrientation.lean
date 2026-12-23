module

public import HodgeLean.Foundations.Program.PrymParabolicIntersectionDualTriangle

@[expose] public section

/-! # The cap-first sign of the affine barycentric dual ray -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- In a positive affine triangle, the dual ray from the first edge midpoint
towards the barycentre, followed by the oriented edge, has negative orientation.
This rules out a positive crossing sign for this ordered local model. -/
theorem positive_triangle_dual_first_orientation_neg (a b c : ℂ)
    (h : 0 < b3_orient ℂ (b - a) (c - a)) :
    b3_orient ℂ ((a + b + c) / 3 - (a + b) / 2) (b - a) < 0 := by
  rw [b3A_orient_swap, hga_triangle_dual_orientation]
  linarith

end HodgeLean.Foundations.Program.G34Native
