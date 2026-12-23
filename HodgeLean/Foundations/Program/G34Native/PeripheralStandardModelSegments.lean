module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardExteriorStemRegions

@[expose] public section

/-! # Explicit straight portions of exterior model stems -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Straight interpolation in complex coordinates. -/
def peripheralModelSegment (x y : ℂ) (t : unitInterval) : ℂ :=
  (1 - (t : ℝ) : ℂ) * x + (t : ℝ) * y

/-- A straight segment with retained avoidance data is a path in the full sphere complement. -/
def peripheralStandardModelSegment (n : ℕ) (x y : ℂ)
    (h : ∀ t, (peripheralModelSegment x y t : OnePoint ℂ) ∉
      Set.range (peripheralStandardBranch n)) :
    Path (X := {v : OnePoint ℂ // v ∉ Set.range (peripheralStandardBranch n)})
      ⟨(x : OnePoint ℂ), by simpa [peripheralModelSegment] using h 0⟩
      ⟨(y : OnePoint ℂ), by simpa [peripheralModelSegment] using h 1⟩ where
  toFun t := ⟨_, h t⟩
  continuous_toFun := (OnePoint.continuous_coe.comp (by
    unfold peripheralModelSegment
    fun_prop)).subtype_mk _
  source' := by apply Subtype.ext; simp [peripheralModelSegment]
  target' := by apply Subtype.ext; simp [peripheralModelSegment]

/-- High horizontal segments are fixed pointwise by every interval twist. -/
theorem peripheral_standard_model_horizontal_fixed (n : ℕ) (a b : Fin (n + 1))
    (x y : ℂ) (hx : x.im = (n : ℝ) + 20) (hy : y.im = (n : ℝ) + 20)
    (t : unitInterval) :
    (peripheralStandardIntervalTwist n a b).sphere
      (peripheralModelSegment x y t : OnePoint ℂ) = peripheralModelSegment x y t := by
  apply peripheral_standard_exterior_stem_point_fixed
  left
  simp only [peripheralModelSegment, Complex.add_im, Complex.mul_im,
    Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.sub_im,
    Complex.one_im, Complex.ofReal_im, sub_zero, zero_mul, add_zero, hx, hy]
  nlinarith

/-- A vertical segment above an exterior puncture is fixed pointwise. -/
theorem peripheral_standard_model_vertical_fixed (n : ℕ) (a b j : Fin (n + 1))
    (hj : j < a ∨ b < j) (x y : ℂ)
    (hx : x.re = peripheralStandardMark n j) (hy : y.re = peripheralStandardMark n j)
    (t : unitInterval) :
    (peripheralStandardIntervalTwist n a b).sphere
      (peripheralModelSegment x y t : OnePoint ℂ) = peripheralModelSegment x y t := by
  apply peripheral_standard_exterior_stem_point_fixed
  right
  refine ⟨j, hj, ?_⟩
  simp only [peripheralModelSegment, Complex.add_re, Complex.mul_re,
    Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.sub_im,
    Complex.one_im, Complex.ofReal_im, sub_zero, zero_mul, sub_zero, hx, hy]
  ring

/-- Positive endpoint heights keep the whole straight segment away from every puncture. -/
theorem peripheral_standard_model_segment_upper (n : ℕ) (x y : ℂ)
    (hx : 0 < x.im) (hy : 0 < y.im) (t : unitInterval) :
    (peripheralModelSegment x y t : OnePoint ℂ) ∉ Set.range (peripheralStandardBranch n) := by
  apply peripheral_standard_upper_avoids
  simp only [peripheralModelSegment, Complex.add_im, Complex.mul_im,
    Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.sub_im,
    Complex.one_im, Complex.ofReal_im, sub_zero, zero_mul, add_zero]
  have h0 := t.property.1
  have h1 := t.property.2
  by_cases ht : (t : ℝ) = 0
  · simpa [ht] using hx
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr h1) hx.le)
      (mul_pos (lt_of_le_of_ne h0 (Ne.symm ht)) hy)

end HodgeLean.Foundations.Program.G34Native
