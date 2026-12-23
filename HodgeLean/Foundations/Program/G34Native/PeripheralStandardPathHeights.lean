module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardHeight
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardModelApproach

@[expose] public section

/-! # Literal heights of the paths in the boundary comparison -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Straight path portions have the affine combination of their endpoint heights. -/
theorem peripheral_standard_segment_height (n : ℕ) (x y : ℂ)
    (h : ∀ t, (peripheralModelSegment x y t : OnePoint ℂ) ∉
      Set.range (peripheralStandardBranch n)) (t : unitInterval) :
    peripheralStandardHeight n (peripheralStandardModelSegment n x y h t) =
      (1 - (t : ℝ)) * x.im + (t : ℝ) * y.im := by
  rw [peripheral_standard_height_coe n _ (peripheralModelSegment x y t) rfl]
  simp [peripheralModelSegment]

/-- The vertical base connector stays strictly above the real axis. -/
theorem peripheral_standard_base_connector_height (n : ℕ) (t : unitInterval) :
    peripheralStandardHeight n (peripheralStandardExteriorBasePath n t) =
      10 + (t : ℝ) * ((n : ℝ) + 10) := by
  rw [peripheral_standard_height_coe n _
    (mr_centre + ((10 + (t : ℝ) * ((n : ℝ) + 10) : ℝ) : ℂ) * Complex.I) rfl]
  simp [mr_centre]

/-- Every standard cut descends with the same linear imaginary coordinate. -/
theorem peripheral_standard_cut_height (n : ℕ) (i : Fin (n + 2)) (t : unitInterval) :
    peripheralStandardHeight n (peripheralStandardPath n i t) = 10 * (1 - 2 * (t : ℝ)) := by
  rw [peripheral_standard_height_coe n _ (-(peripheralStandardAffineArc n i t))
    (peripheral_standard_affine_arc_projection n i t).symm]
  change -(20 * (t : ℝ) - 10) = _
  ring

/-- Positive block circles have height `r cos(2πt)`. -/
theorem peripheral_standard_circle_height (n : ℕ) (a b : Fin (n + 1))
    (r : ℝ) (hr : 0 ≤ r) (hin : peripheralStandardIntervalRadius a b < r)
    (hout : r < peripheralStandardIntervalRadius a b + 1) (t : unitInterval) :
    peripheralStandardHeight n (peripheralStandardGapCircle n a b r hr hin hout t) =
      r * Real.cos ((t : ℝ) * (2 * Real.pi)) := by
  rw [peripheral_standard_height_coe n _ (peripheralStandardGapCirclePoint n a b r t) rfl]
  have he : (Complex.exp (((t : ℝ) * (2 * Real.pi) : ℝ) * Complex.I)).re =
      Real.cos ((t : ℝ) * (2 * Real.pi)) := Complex.exp_ofReal_mul_I_re _
  simp only [peripheralStandardGapCirclePoint, Complex.add_im, Complex.mul_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_mul, add_zero, he]
  simp only [peripheralStandardIntervalCenter, Complex.ofReal_im, zero_add]
  ring

/-- A standard cut meets the real axis at its literal regular waist. -/
theorem peripheral_standard_cut_midpoint (n : ℕ) (i : Fin (n + 2)) :
    (peripheralStandardPath n i ⟨1 / 2, by norm_num⟩ : OnePoint ℂ) =
      ((peripheralStandardWaist n i : ℂ) : OnePoint ℂ) := by
  change peripheralStandardArc n i ⟨1 / 2, by norm_num⟩ = _
  rw [← peripheral_standard_affine_arc_projection]
  congr 1
  apply Complex.ext <;> norm_num [peripheralStandardAffineArc]

end HodgeLean.Foundations.Program.G34Native
