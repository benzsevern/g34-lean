module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardExteriorBase

@[expose] public section

/-! # The two exterior portions of model stems -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Every horizontal path at the model height stays beyond every outer boundary. -/
theorem peripheral_standard_high_region (n : ℕ) (a b : Fin (n + 1))
    (z : ℂ) (hz : (n : ℝ) + 20 ≤ z.im) :
    peripheralIntervalOuter (peripheralStandardIntervalRadius a b)
      (peripheralStandardIntervalBaseRadius n a b) <
      ‖z - peripheralStandardIntervalCenter n a b‖ := by
  have hm := (peripheral_interval_radius_margins (peripheralStandardIntervalRadius a b)
    (peripheralStandardIntervalBaseRadius n a b)).2
  have hb : (b.val : ℝ) ≤ n := by exact_mod_cast (Nat.le_of_lt_succ b.isLt)
  have ha : (0 : ℝ) ≤ a.val := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have ht := Complex.abs_im_le_norm (z - peripheralStandardIntervalCenter n a b)
  have hi : (z - peripheralStandardIntervalCenter n a b).im = z.im := by
    simp [peripheralStandardIntervalCenter]
  rw [hi, abs_of_nonneg (by linarith)] at ht
  dsimp [peripheralStandardIntervalRadius] at hm ⊢
  linarith

/-- The full vertical line over an exterior puncture misses the annular band. -/
theorem peripheral_standard_exterior_vertical_region (n : ℕ) (a b j : Fin (n + 1))
    (hj : j < a ∨ b < j) (z : ℂ) (hz : z.re = peripheralStandardMark n j) :
    peripheralIntervalOuter (peripheralStandardIntervalRadius a b)
      (peripheralStandardIntervalBaseRadius n a b) <
      ‖z - peripheralStandardIntervalCenter n a b‖ := by
  have hm := (peripheral_interval_radius_margins (peripheralStandardIntervalRadius a b)
    (peripheralStandardIntervalBaseRadius n a b)).2
  have hd := peripheral_standard_interval_outside n a b j hj
  have ht := Complex.abs_re_le_norm (z - peripheralStandardIntervalCenter n a b)
  have he : |(z - peripheralStandardIntervalCenter n a b).re| =
      ‖(peripheralStandardMark n j : ℂ) - peripheralStandardIntervalCenter n a b‖ := by
    have heq : (peripheralStandardMark n j : ℂ) - peripheralStandardIntervalCenter n a b =
        (((peripheralStandardMark n j -
          (peripheralStandardMark n a + peripheralStandardMark n b) / 2 : ℝ)) : ℂ) := by
      simp only [peripheralStandardIntervalCenter, Complex.ofReal_sub,
        Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_ofNat]
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
    simp [peripheralStandardIntervalCenter, hz]
  rw [he] at ht
  linarith

/-- The twist fixes every point of either exterior model-stem portion. -/
theorem peripheral_standard_exterior_stem_point_fixed (n : ℕ) (a b : Fin (n + 1))
    (z : ℂ)
    (hz : (n : ℝ) + 20 ≤ z.im ∨
      ∃ j : Fin (n + 1), (j < a ∨ b < j) ∧ z.re = peripheralStandardMark n j) :
    (peripheralStandardIntervalTwist n a b).sphere (z : OnePoint ℂ) = z := by
  have hregion : peripheralIntervalOuter (peripheralStandardIntervalRadius a b)
      (peripheralStandardIntervalBaseRadius n a b) ≤
      ‖z - peripheralStandardIntervalCenter n a b‖ := by
    rcases hz with hh | ⟨j, hj, he⟩
    · exact (peripheral_standard_high_region n a b z hh).le
    · exact (peripheral_standard_exterior_vertical_region n a b j hj z he).le
  apply (peripheralStandardIntervalCoordinate n a b).injective
  rw [peripheral_standard_interval_twist_coordinate, peripheral_standard_interval_coordinate_coe]
  change ((peripheralRadialHomeomorph _ _)
    (z - peripheralStandardIntervalCenter n a b) : OnePoint ℂ) = _
  rw [peripheral_annulus_plane_fixed (peripheral_interval_radii _ _).2.1 _ (Or.inr hregion)]

end HodgeLean.Foundations.Program.G34Native
