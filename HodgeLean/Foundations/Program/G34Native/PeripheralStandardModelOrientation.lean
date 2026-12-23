module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardGapCircle

@[expose] public section

/-! # A sign check for the positive model boundary -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- At a quarter turn the positive circle moves from its upper point to its
left point. Reversing its angular sign changes this value for a positive radius. -/
theorem peripheral_standard_model_positive_quarter (n : ℕ) (a b : Fin (n + 1)) (r : ℝ) :
    peripheralStandardGapCirclePoint n a b r ⟨1 / 4, by norm_num⟩ =
      peripheralStandardIntervalCenter n a b - (r : ℂ) := by
  have he : ((1 / 4 : ℝ) * (2 * Real.pi) : ℝ) = Real.pi / 2 := by ring
  simp only [peripheralStandardGapCirclePoint, he, Complex.ofReal_div,
    Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
  have hi : Complex.I * ((r : ℂ) * Complex.I) = -(r : ℂ) := by
    calc
      Complex.I * ((r : ℂ) * Complex.I) = (r : ℂ) * (Complex.I * Complex.I) := by ring
      _ = -(r : ℂ) := by rw [Complex.I_mul_I, mul_neg_one]
  rw [hi, sub_eq_add_neg]

end HodgeLean.Foundations.Program.G34Native
