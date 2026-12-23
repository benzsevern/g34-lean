module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardBoundaryWaists

@[expose] public section

/-! # Positive circles in the full gap around a finite block -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- A positive circle starting at the upper point of its radius. -/
def peripheralStandardGapCirclePoint (n : ℕ) (a b : Fin (n + 1))
    (r : ℝ) (t : unitInterval) : ℂ :=
  peripheralStandardIntervalCenter n a b +
    Complex.exp (((t : ℝ) * (2 * Real.pi) : ℝ) * Complex.I) * (r * Complex.I)

/-- The centered norm is the prescribed radius, without an angular restriction. -/
theorem peripheral_standard_gap_circle_norm (n : ℕ) (a b : Fin (n + 1))
    (r : ℝ) (hr : 0 ≤ r) (t : unitInterval) :
    ‖peripheralStandardGapCirclePoint n a b r t -
      peripheralStandardIntervalCenter n a b‖ = r := by
  simp [peripheralStandardGapCirclePoint, norm_mul, Complex.norm_exp,
    Complex.mul_re, Real.norm_eq_abs, abs_of_nonneg hr]

/-- The circle avoids every standard puncture, including those outside the block. -/
theorem peripheral_standard_gap_circle_avoids (n : ℕ) (a b : Fin (n + 1))
    (r : ℝ) (hr : 0 ≤ r) (hin : peripheralStandardIntervalRadius a b < r)
    (hout : r < peripheralStandardIntervalRadius a b + 1) (t : unitInterval) :
    (peripheralStandardGapCirclePoint n a b r t : OnePoint ℂ) ∉
      Set.range (peripheralStandardBranch n) := by
  apply peripheral_standard_boundary_gap_avoids n a b
  · rwa [peripheral_standard_gap_circle_norm n a b r hr t]
  · rwa [peripheral_standard_gap_circle_norm n a b r hr t]

/-- The upper point of a gap circle in the actual punctured sphere. -/
def peripheralStandardGapTop (n : ℕ) (a b : Fin (n + 1))
    (r : ℝ) (hr : 0 ≤ r) (hin : peripheralStandardIntervalRadius a b < r)
    (hout : r < peripheralStandardIntervalRadius a b + 1) :
    {v : OnePoint ℂ // v ∉ Set.range (peripheralStandardBranch n)} :=
  ⟨(peripheralStandardIntervalCenter n a b + r * Complex.I : ℂ), by
    simpa [peripheralStandardGapCirclePoint] using
      peripheral_standard_gap_circle_avoids n a b r hr hin hout 0⟩

/-- The full positive circle, with both endpoints retained literally. -/
def peripheralStandardGapCircle (n : ℕ) (a b : Fin (n + 1))
    (r : ℝ) (hr : 0 ≤ r) (hin : peripheralStandardIntervalRadius a b < r)
    (hout : r < peripheralStandardIntervalRadius a b + 1) :
    Path (peripheralStandardGapTop n a b r hr hin hout)
      (peripheralStandardGapTop n a b r hr hin hout) where
  toFun t := ⟨_, peripheral_standard_gap_circle_avoids n a b r hr hin hout t⟩
  continuous_toFun := (OnePoint.continuous_coe.comp (by
    unfold peripheralStandardGapCirclePoint
    fun_prop)).subtype_mk _
  source' := by
    apply Subtype.ext
    simp [peripheralStandardGapCirclePoint, peripheralStandardGapTop]
  target' := by
    apply Subtype.ext
    simp [peripheralStandardGapCirclePoint, peripheralStandardGapTop,
      Complex.ofReal_mul, Complex.exp_two_pi_mul_I]

end HodgeLean.Foundations.Program.G34Native
