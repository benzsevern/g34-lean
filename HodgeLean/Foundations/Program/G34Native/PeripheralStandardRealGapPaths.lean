module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardModelRadialPath

@[expose] public section

/-! # Real connectors between regular radii on either side of a block -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- On either real side of the block, interpolation has the interpolated centered radius. -/
theorem peripheral_standard_real_gap_segment_norm (n : ℕ) (a b : Fin (n + 1))
    (σ : ℝ) (hσ : |σ| = 1) (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (t : unitInterval) :
    ‖peripheralModelSegment (peripheralStandardIntervalCenter n a b + ((σ * r : ℝ) : ℂ))
        (peripheralStandardIntervalCenter n a b + ((σ * s : ℝ) : ℂ)) t -
      peripheralStandardIntervalCenter n a b‖ = (1 - (t : ℝ)) * r + (t : ℝ) * s := by
  have he : peripheralModelSegment (peripheralStandardIntervalCenter n a b + ((σ * r : ℝ) : ℂ))
        (peripheralStandardIntervalCenter n a b + ((σ * s : ℝ) : ℂ)) t -
      peripheralStandardIntervalCenter n a b =
      ((σ * ((1 - (t : ℝ)) * r + (t : ℝ) * s) : ℝ) : ℂ) := by
    dsimp [peripheralModelSegment]
    push_cast
    ring
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_mul, hσ, one_mul,
    abs_of_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) hr)
      (mul_nonneg t.property.1 hs))]

/-- The real connector stays in the same puncture-free side gap for its whole length. -/
theorem peripheral_standard_real_gap_segment_avoids (n : ℕ) (a b : Fin (n + 1))
    (σ : ℝ) (hσ : |σ| = 1) (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hrin : peripheralStandardIntervalRadius a b < r)
    (hrout : r < peripheralStandardIntervalRadius a b + 1)
    (hsin : peripheralStandardIntervalRadius a b < s)
    (hsout : s < peripheralStandardIntervalRadius a b + 1) (t : unitInterval) :
    (peripheralModelSegment (peripheralStandardIntervalCenter n a b + ((σ * r : ℝ) : ℂ))
      (peripheralStandardIntervalCenter n a b + ((σ * s : ℝ) : ℂ)) t : OnePoint ℂ) ∉
        Set.range (peripheralStandardBranch n) := by
  have hg : (1 - (t : ℝ)) * r + (t : ℝ) * s ∈
      Set.Ioo (peripheralStandardIntervalRadius a b) (peripheralStandardIntervalRadius a b + 1) :=
    convex_Ioo _ _ ⟨hrin, hrout⟩ ⟨hsin, hsout⟩
      (sub_nonneg.mpr t.property.2) t.property.1 (by ring)
  apply peripheral_standard_boundary_gap_avoids
  · rw [peripheral_standard_real_gap_segment_norm n a b σ hσ r s hr hs t]
    exact hg.1
  · rw [peripheral_standard_real_gap_segment_norm n a b σ hσ r s hr hs t]
    exact hg.2

/-- The actual path joining the two regular real gap points. -/
def peripheralStandardRealGapPath (n : ℕ) (a b : Fin (n + 1))
    (σ : ℝ) (hσ : |σ| = 1) (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hrin : peripheralStandardIntervalRadius a b < r)
    (hrout : r < peripheralStandardIntervalRadius a b + 1)
    (hsin : peripheralStandardIntervalRadius a b < s)
    (hsout : s < peripheralStandardIntervalRadius a b + 1) :=
  peripheralStandardModelSegment n _ _
    (peripheral_standard_real_gap_segment_avoids n a b σ hσ r s hr hs hrin hrout hsin hsout)

end HodgeLean.Foundations.Program.G34Native
