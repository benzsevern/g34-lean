module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardExteriorModelStem
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardOuterModelBoundary

@[expose] public section

/-! # Pointwise fixation of the common outer approach -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Points above the outer radius belong to the fixed exterior region. -/
theorem peripheral_standard_above_outer_fixed (n : ℕ) (a b : Fin (n + 1)) (z : ℂ)
    (hz : peripheralIntervalOuter (peripheralStandardIntervalRadius a b)
      (peripheralStandardIntervalBaseRadius n a b) ≤ z.im) :
    (peripheralStandardIntervalTwist n a b).sphere (z : OnePoint ℂ) = z := by
  have hh : peripheralIntervalOuter (peripheralStandardIntervalRadius a b)
      (peripheralStandardIntervalBaseRadius n a b) ≤
        ‖z - peripheralStandardIntervalCenter n a b‖ := by
    have he : (z - peripheralStandardIntervalCenter n a b).im = z.im := by
      simp [peripheralStandardIntervalCenter]
    have hn := Complex.abs_im_le_norm (z - peripheralStandardIntervalCenter n a b)
    rw [he] at hn
    exact hz.trans ((le_abs_self _).trans hn)
  apply (peripheralStandardIntervalCoordinate n a b).injective
  rw [peripheral_standard_interval_twist_coordinate, peripheral_standard_interval_coordinate_coe]
  change ((peripheralRadialHomeomorph _ _) (z - peripheralStandardIntervalCenter n a b) :
    OnePoint ℂ) = _
  rw [peripheral_annulus_plane_fixed (peripheral_interval_radii _ _).2.1 _ (Or.inr hh)]

/-- The common approach is fixed pointwise when it ends at or beyond the outer radius. -/
theorem peripheral_standard_model_approach_fixed (n : ℕ) (a b : Fin (n + 1))
    (r : ℝ) (hr : 0 < r) (hin : peripheralStandardIntervalRadius a b < r)
    (hout : r < peripheralStandardIntervalRadius a b + 1)
    (hro : peripheralIntervalOuter (peripheralStandardIntervalRadius a b)
      (peripheralStandardIntervalBaseRadius n a b) ≤ r) (t : unitInterval) :
    (peripheralStandardIntervalTwist n a b).sphere
      (peripheralStandardModelApproach n a b r hr hin hout t : OnePoint ℂ) =
      peripheralStandardModelApproach n a b r hr hin hout t := by
  have hh : peripheralIntervalOuter (peripheralStandardIntervalRadius a b)
      (peripheralStandardIntervalBaseRadius n a b) ≤ (n : ℝ) + 20 := by
    have hm := (peripheral_interval_radius_margins (peripheralStandardIntervalRadius a b)
      (peripheralStandardIntervalBaseRadius n a b)).2
    have hb : (b.val : ℝ) ≤ n := by exact_mod_cast (Nat.le_of_lt_succ b.isLt)
    have ha : (0 : ℝ) ≤ a.val := Nat.cast_nonneg _
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    dsimp [peripheralStandardIntervalRadius] at hm ⊢
    linarith
  let x : ℂ := mr_centre + (((n : ℝ) + 20 : ℝ) : ℂ) * Complex.I
  let y : ℂ := peripheralStandardIntervalCenter n a b +
    (((n : ℝ) + 20 : ℝ) : ℂ) * Complex.I
  let z : ℂ := peripheralStandardIntervalCenter n a b + r * Complex.I
  have hx : 0 < x.im := by simp [x, mr_centre]; positivity
  have hy : 0 < y.im := by simp [y, peripheralStandardIntervalCenter]; positivity
  have hz : 0 < z.im := by simpa [z, peripheralStandardIntervalCenter] using hr
  apply peripheral_path_trans_pointwise
    (fun v : {v : OnePoint ℂ // v ∉ Set.range (peripheralStandardBranch n)} => (peripheralStandardIntervalTwist n a b).sphere (v : OnePoint ℂ))
    (fun v : {v : OnePoint ℂ // v ∉ Set.range (peripheralStandardBranch n)} => (v : OnePoint ℂ))
    (peripheralStandardModelSegment n x y
      (peripheral_standard_model_segment_upper n x y hx hy))
    (peripheralStandardModelSegment n y z
      (peripheral_standard_model_segment_upper n y z hy hz)) _ _ t
  · intro u
    exact peripheral_standard_model_horizontal_fixed n a b x y
      (by simp [x, mr_centre]) (by simp [y, peripheralStandardIntervalCenter]) u
  · intro u
    apply peripheral_standard_above_outer_fixed
    have he : (peripheralModelSegment y z u).im =
        (1 - (u : ℝ)) * ((n : ℝ) + 20) + (u : ℝ) * r := by
      simp [peripheralModelSegment, y, z, peripheralStandardIntervalCenter]
    rw [he]
    nlinarith [mul_nonneg (sub_nonneg.mpr u.property.2) (sub_nonneg.mpr hh),
      mul_nonneg u.property.1 (sub_nonneg.mpr hro)]

end HodgeLean.Foundations.Program.G34Native
