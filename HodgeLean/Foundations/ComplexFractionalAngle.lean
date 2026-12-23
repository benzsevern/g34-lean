module

public import Mathlib

@[expose] public section

/-! # Fractional angles of complex numbers -/

noncomputable section

namespace HodgeLean.Papers

/-- **The angle of a complex number**: `α ∈ [0, 1)` with `z = |z| e^{2πiα}` (and `0` for `z = 0`).
Source: G32 v0.16, Subsection 3.1 (eigenvalues `e^{2πiα_k}` with `0 ≤ α_k < 1`). -/
def g32h_angle (z : ℂ) : ℝ :=
  toIcoMod Real.two_pi_pos 0 (Complex.arg z) / (2 * Real.pi)

example : g32h_angle 1 = 0 := by
  simp [g32h_angle]

end HodgeLean.Papers
