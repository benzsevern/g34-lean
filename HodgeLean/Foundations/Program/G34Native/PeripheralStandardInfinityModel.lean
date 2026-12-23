module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardBlockPathRegions
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardHeightFixed

@[expose] public section

/-! # One exterior clockwise representative for the infinity mark -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- A radius in the outer eighth of the full finite block's unit gap. -/
def peripheralStandardInfinityModelRadius (n : ℕ) : ℝ :=
  peripheralStandardIntervalRadius (0 : Fin (n + 1)) (Fin.last n) + 7 / 8

/-- The selected infinity-model circle has positive radius in the full-block gap. -/
theorem peripheral_standard_infinity_model_radius (n : ℕ) :
    0 < peripheralStandardInfinityModelRadius n ∧
    peripheralStandardIntervalRadius (0 : Fin (n + 1)) (Fin.last n) < peripheralStandardInfinityModelRadius n ∧
    peripheralStandardInfinityModelRadius n <
      peripheralStandardIntervalRadius (0 : Fin (n + 1)) (Fin.last n) + 1 := by
  have hr := peripheral_standard_interval_radius_nonneg (0 : Fin (n + 1)) (Fin.last n) (Fin.zero_le _)
  dsimp [peripheralStandardInfinityModelRadius]
  constructor
  · linarith
  · constructor <;> linarith

/-- The upper point on the selected full-block circle. -/
def peripheralStandardInfinityModelPoint (n : ℕ) :=
  peripheralStandardGapTop n 0 (Fin.last n) _ (peripheral_standard_infinity_model_radius n).1.le
    (peripheral_standard_infinity_model_radius n).2.1 (peripheral_standard_infinity_model_radius n).2.2

/-- The clockwise circle at infinity. -/
def peripheralStandardInfinityModelCircle (n : ℕ) :
    Path (peripheralStandardInfinityModelPoint n) (peripheralStandardInfinityModelPoint n) :=
  (peripheralStandardGapCircle n 0 (Fin.last n) _ (peripheral_standard_infinity_model_radius n).1.le
    (peripheral_standard_infinity_model_radius n).2.1 (peripheral_standard_infinity_model_radius n).2.2).symm

/-- The common-height approach to the infinity circle. -/
def peripheralStandardInfinityModelStem (n : ℕ) :
    Path (peripheralStandardExteriorBase n) (peripheralStandardInfinityModelPoint n) :=
  peripheralStandardModelApproach n 0 (Fin.last n) _ (peripheral_standard_infinity_model_radius n).1
    (peripheral_standard_infinity_model_radius n).2.1 (peripheral_standard_infinity_model_radius n).2.2

/-- Moving the block center costs at most the difference of the full and selected half-widths. -/
theorem peripheral_standard_full_block_center_bound (n : ℕ) (a b : Fin (n + 1)) :
    ‖peripheralStandardIntervalCenter n 0 (Fin.last n) - peripheralStandardIntervalCenter n a b‖ ≤
      peripheralStandardIntervalRadius (0 : Fin (n + 1)) (Fin.last n) - peripheralStandardIntervalRadius a b := by
  have he : peripheralStandardIntervalCenter n 0 (Fin.last n) - peripheralStandardIntervalCenter n a b =
      ((((n : ℝ) - (a.val : ℝ) - (b.val : ℝ)) / 2 : ℝ) : ℂ) := by
    dsimp [peripheralStandardIntervalCenter, peripheralStandardMark]
    simp only [Fin.val_zero, Fin.val_last, Nat.cast_zero]
    push_cast
    ring
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_le]
  have hb : (b.val : ℝ) ≤ n := by exact_mod_cast (Nat.le_of_lt_succ b.isLt)
  have ha : (0 : ℝ) ≤ a.val := Nat.cast_nonneg _
  dsimp [peripheralStandardIntervalRadius]
  simp only [Fin.val_zero, Fin.val_last, Nat.cast_zero, sub_zero]
  constructor <;> linarith

/-- The whole infinity circle lies beyond the actual outer radius of every finite block. -/
theorem peripheral_standard_infinity_model_circle_fixed (n : ℕ) (a b : Fin (n + 1))
    (t : unitInterval) :
    (peripheralStandardIntervalTwist n a b).sphere
      (peripheralStandardInfinityModelCircle n t : OnePoint ℂ) = peripheralStandardInfinityModelCircle n t := by
  let z := peripheralStandardGapCirclePoint n 0 (Fin.last n) (peripheralStandardInfinityModelRadius n)
    (unitInterval.symm t)
  change (peripheralStandardIntervalTwist n a b).sphere (z : OnePoint ℂ) = z
  apply peripheral_standard_radial_fixed
  right
  have hc : ‖z - peripheralStandardIntervalCenter n 0 (Fin.last n)‖ = peripheralStandardInfinityModelRadius n :=
    peripheral_standard_gap_circle_norm n 0 (Fin.last n) _ (peripheral_standard_infinity_model_radius n).1.le _
  have ht := norm_add_le (z - peripheralStandardIntervalCenter n a b)
    (peripheralStandardIntervalCenter n a b - peripheralStandardIntervalCenter n 0 (Fin.last n))
  rw [sub_add_sub_cancel, hc,
    norm_sub_rev (peripheralStandardIntervalCenter n a b) (peripheralStandardIntervalCenter n 0 (Fin.last n))] at ht
  have hm := peripheral_standard_full_block_center_bound n a b
  have ho := (peripheral_interval_radius_margins (peripheralStandardIntervalRadius a b)
    (peripheralStandardIntervalBaseRadius n a b)).2
  dsimp [peripheralStandardInfinityModelRadius] at ht
  linarith

/-- The infinity approach stays above the full-block outer-eighth radius. -/
theorem peripheral_standard_infinity_model_stem_height (n : ℕ) :
    ∀ t, peripheralStandardInfinityModelRadius n ≤ peripheralStandardHeight n (peripheralStandardInfinityModelStem n t) := by
  let r := peripheralStandardInfinityModelRadius n
  let x : ℂ := mr_centre + (((n : ℝ) + 20 : ℝ) : ℂ) * Complex.I
  let y : ℂ := peripheralStandardIntervalCenter n 0 (Fin.last n) +
    (((n : ℝ) + 20 : ℝ) : ℂ) * Complex.I
  let z : ℂ := peripheralStandardIntervalCenter n 0 (Fin.last n) + r * Complex.I
  have hr : 0 < r := (peripheral_standard_infinity_model_radius n).1
  have hh : r ≤ (n : ℝ) + 20 := by
    dsimp [r, peripheralStandardInfinityModelRadius, peripheralStandardIntervalRadius]
    simp only [Fin.val_zero, Fin.val_last, Nat.cast_zero, sub_zero]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hx : 0 < x.im := by simp [x, mr_centre]; positivity
  have hy : 0 < y.im := by simp [y, peripheralStandardIntervalCenter]; positivity
  have hz : 0 < z.im := by simpa [z, peripheralStandardIntervalCenter] using hr
  have hs (v w : ℂ) (hv : r ≤ v.im) (hw : r ≤ w.im)
      (h : ∀ t, (peripheralModelSegment v w t : OnePoint ℂ) ∉ Set.range (peripheralStandardBranch n)) :
      ∀ t, r ≤ peripheralStandardHeight n (peripheralStandardModelSegment n v w h t) := by
    intro t
    rw [peripheral_standard_segment_height]
    nlinarith [mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr hv),
      mul_nonneg t.property.1 (sub_nonneg.mpr hw)]
  exact peripheral_path_region_trans (fun v => r ≤ peripheralStandardHeight n v)
    (peripheralStandardModelSegment n x y (peripheral_standard_model_segment_upper n x y hx hy))
    (peripheralStandardModelSegment n y z (peripheral_standard_model_segment_upper n y z hy hz))
    (hs x y (by simpa [x, mr_centre] using hh) (by simpa [y, peripheralStandardIntervalCenter] using hh) _)
    (hs y z (by simpa [y, peripheralStandardIntervalCenter] using hh) (by simp [z, peripheralStandardIntervalCenter]) _)

/-- Every finite block twist fixes the whole infinity approach pointwise. -/
theorem peripheral_standard_infinity_model_stem_fixed (n : ℕ) (a b : Fin (n + 1))
    (t : unitInterval) :
    (peripheralStandardIntervalTwist n a b).punctured (peripheralStandardInfinityModelStem n t) =
      peripheralStandardInfinityModelStem n t := by
  have hm := peripheral_standard_full_block_center_bound n a b
  have hn := norm_nonneg (peripheralStandardIntervalCenter n 0 (Fin.last n) - peripheralStandardIntervalCenter n a b)
  have ho := (peripheral_interval_radius_margins (peripheralStandardIntervalRadius a b)
    (peripheralStandardIntervalBaseRadius n a b)).2
  have hb : peripheralIntervalOuter (peripheralStandardIntervalRadius a b)
      (peripheralStandardIntervalBaseRadius n a b) ≤ peripheralStandardInfinityModelRadius n := by
    dsimp [peripheralStandardInfinityModelRadius]
    linarith
  exact peripheral_standard_height_above_outer_fixed n a b _
    (hb.trans (peripheral_standard_infinity_model_stem_height n t))

end HodgeLean.Foundations.Program.G34Native
