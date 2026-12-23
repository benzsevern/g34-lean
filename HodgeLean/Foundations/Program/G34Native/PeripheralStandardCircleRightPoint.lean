module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardModelOrientation

@[expose] public section

/-! # The right real endpoint of the positive circle's lower half -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- At three quarters of a positive turn the circle reaches its right real point. -/
theorem peripheral_standard_model_positive_three_quarters (n : ℕ)
    (a b : Fin (n + 1)) (r : ℝ) :
    peripheralStandardGapCirclePoint n a b r ⟨3 / 4, by norm_num⟩ =
      peripheralStandardIntervalCenter n a b + (r : ℂ) := by
  have he : (((3 / 4 : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
      (Real.pi : ℂ) * Complex.I + ((Real.pi : ℂ) / 2) * Complex.I := by
    push_cast
    ring
  simp only [peripheralStandardGapCirclePoint, he, Complex.exp_add,
    Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I, neg_mul, one_mul]
  have hi : (-Complex.I) * ((r : ℂ) * Complex.I) = (r : ℂ) := by
    calc
      (-Complex.I) * ((r : ℂ) * Complex.I) = -(r : ℂ) * (Complex.I * Complex.I) := by ring
      _ = (r : ℂ) := by rw [Complex.I_mul_I]; ring
  rw [← neg_mul, hi]

end HodgeLean.Foundations.Program.G34Native
