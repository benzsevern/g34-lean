module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardIntervalFixedDisks
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardAffinePresentation

@[expose] public section

/-! # The fixed exterior of every standard finite annulus -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- A circle outside twice a bound for all marks is outside the retained annular support. -/
theorem peripheral_standard_interval_far_region (n : ℕ) (a b : Fin (n + 1))
    (R : ℝ) (hR : ∀ i : Fin (n + 1), ‖(peripheralStandardMark n i : ℂ)‖ ≤ R)
    (z : ℂ) (hz : 2 * R ≤ ‖z‖) :
    peripheralIntervalOuter (peripheralStandardIntervalRadius a b)
      (peripheralStandardIntervalBaseRadius n a b) ≤
        ‖z - peripheralStandardIntervalCenter n a b‖ := by
  have hcenter : ‖peripheralStandardIntervalCenter n a b‖ ≤ R := by
    have heq : peripheralStandardIntervalCenter n a b =
        ((peripheralStandardMark n a : ℂ) + (peripheralStandardMark n b : ℂ)) / 2 := by
      simp only [peripheralStandardIntervalCenter, Complex.ofReal_div, Complex.ofReal_add,
        Complex.ofReal_ofNat]
    rw [heq, norm_div, Complex.norm_ofNat]
    have ht := norm_add_le (peripheralStandardMark n a : ℂ) (peripheralStandardMark n b : ℂ)
    have ha := hR a
    have hb := hR b
    linarith
  have hzero := hR ⟨0, by omega⟩
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hzero' : 11 / 2 + (n : ℝ) / 2 ≤ R := by
    have hh : (n : ℝ) / 2 - -11 / 2 ≤ R := by
      simpa only [peripheralStandardMark, Nat.cast_zero, add_zero, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonpos (by linarith : -11 / 2 - (n : ℝ) / 2 ≤ 0),
        neg_sub, neg_neg] using hzero
    linarith
  have hb : (b.val : ℝ) ≤ n := by exact_mod_cast (Nat.le_of_lt_succ b.isLt)
  have ha : (0 : ℝ) ≤ a.val := Nat.cast_nonneg _
  have hm := (peripheral_interval_radius_margins (peripheralStandardIntervalRadius a b)
    (peripheralStandardIntervalBaseRadius n a b)).2
  have ht := norm_add_le (z - peripheralStandardIntervalCenter n a b)
    (peripheralStandardIntervalCenter n a b)
  rw [sub_add_cancel] at ht
  dsimp [peripheralStandardIntervalRadius] at hm ⊢
  linarith

/-- The actual standard twist fixes every point in that exterior. -/
theorem peripheral_standard_interval_twist_fixed_far (n : ℕ) (a b : Fin (n + 1))
    (R : ℝ) (hR : ∀ i : Fin (n + 1), ‖(peripheralStandardMark n i : ℂ)‖ ≤ R)
    (z : ℂ) (hz : 2 * R ≤ ‖z‖) :
    (peripheralStandardIntervalTwist n a b).sphere (z : OnePoint ℂ) = z := by
  apply (peripheralStandardIntervalCoordinate n a b).injective
  rw [peripheral_standard_interval_twist_coordinate,
    peripheral_standard_interval_coordinate_coe]
  change ((peripheralRadialHomeomorph _ _) (z - peripheralStandardIntervalCenter n a b) : OnePoint ℂ) = _
  rw [peripheral_annulus_plane_fixed (peripheral_interval_radii _ _).2.1 _
    (Or.inr (peripheral_standard_interval_far_region n a b R hR z hz))]

end HodgeLean.Foundations.Program.G34Native
