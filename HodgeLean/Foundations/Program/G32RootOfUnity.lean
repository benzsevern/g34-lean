module

public import HodgeLean.Foundations.Program.G32GroupDefs

@[expose] public section

noncomputable section

namespace HodgeLean.Papers

/-- `ω² + ω + 1 = 0`, the hypothesis of the printed certificates.
Source: `ω` is a primitive cube root of unity (Mathlib's `Complex.isPrimitiveRoot_exp`). -/
theorem g32h_omega_sq_add : g32h_omega ^ 2 + g32h_omega + 1 = 0 := by
  have h := (Complex.isPrimitiveRoot_exp 3 (by norm_num)).geom_sum_eq_zero (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one] at h
  rw [g32h_omega, show 2 * Real.pi * Complex.I / 3 = 2 * Real.pi * Complex.I / (3 : ℕ) by
    norm_num]
  linear_combination h

end HodgeLean.Papers
