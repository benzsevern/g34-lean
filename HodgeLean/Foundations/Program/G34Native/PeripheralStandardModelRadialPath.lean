module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardModelApproach

@[expose] public section

/-! # Literal radial portions between two gap circles -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The centered radius on a straight vertical radial portion is affine in its parameter. -/
theorem peripheral_standard_model_radial_norm (n : ℕ) (a b : Fin (n + 1))
    (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (t : unitInterval) :
    ‖peripheralModelSegment (peripheralStandardIntervalCenter n a b + r * Complex.I)
        (peripheralStandardIntervalCenter n a b + s * Complex.I) t -
      peripheralStandardIntervalCenter n a b‖ = (1 - (t : ℝ)) * r + (t : ℝ) * s := by
  have he : peripheralModelSegment (peripheralStandardIntervalCenter n a b + r * Complex.I)
        (peripheralStandardIntervalCenter n a b + s * Complex.I) t -
      peripheralStandardIntervalCenter n a b =
      (((1 - (t : ℝ)) * r + (t : ℝ) * s : ℝ) : ℂ) * Complex.I := by
    dsimp [peripheralModelSegment]
    push_cast
    ring
  rw [he, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) hr)
      (mul_nonneg t.property.1 hs))]

/-- Every point of the radial portion stays in the full puncture-free gap. -/
theorem peripheral_standard_model_radial_avoids (n : ℕ) (a b : Fin (n + 1))
    (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hrin : peripheralStandardIntervalRadius a b < r)
    (hrout : r < peripheralStandardIntervalRadius a b + 1)
    (hsin : peripheralStandardIntervalRadius a b < s)
    (hsout : s < peripheralStandardIntervalRadius a b + 1) (t : unitInterval) :
    (peripheralModelSegment (peripheralStandardIntervalCenter n a b + r * Complex.I)
      (peripheralStandardIntervalCenter n a b + s * Complex.I) t : OnePoint ℂ) ∉
        Set.range (peripheralStandardBranch n) := by
  have hg : (1 - (t : ℝ)) * r + (t : ℝ) * s ∈
      Set.Ioo (peripheralStandardIntervalRadius a b) (peripheralStandardIntervalRadius a b + 1) :=
    convex_Ioo _ _ ⟨hrin, hrout⟩ ⟨hsin, hsout⟩
      (sub_nonneg.mpr t.property.2) t.property.1 (by ring)
  apply peripheral_standard_boundary_gap_avoids
  · rw [peripheral_standard_model_radial_norm n a b r s hr hs t]
    exact hg.1
  · rw [peripheral_standard_model_radial_norm n a b r s hr hs t]
    exact hg.2

/-- The actual radial path, retaining its two regular endpoints. -/
def peripheralStandardModelRadialPath (n : ℕ) (a b : Fin (n + 1))
    (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hrin : peripheralStandardIntervalRadius a b < r)
    (hrout : r < peripheralStandardIntervalRadius a b + 1)
    (hsin : peripheralStandardIntervalRadius a b < s)
    (hsout : s < peripheralStandardIntervalRadius a b + 1) :
    Path (peripheralStandardGapTop n a b r hr hrin hrout)
      (peripheralStandardGapTop n a b s hs hsin hsout) :=
  peripheralStandardModelSegment n _ _
    (peripheral_standard_model_radial_avoids n a b r s hr hs hrin hrout hsin hsout)

end HodgeLean.Foundations.Program.G34Native
