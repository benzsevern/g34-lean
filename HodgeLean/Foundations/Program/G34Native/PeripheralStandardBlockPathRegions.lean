module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardBlockPaths
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardSegmentUpper
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardRadialFixed
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardModelApproachFixed

@[expose] public section

/-! # Upper and fixed regions of the actual finite stem portions -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The outer approach is fixed pointwise by the block twist. -/
theorem peripheral_standard_block_approach_fixed {n : ℕ} (a b : Fin (n + 1))
    (hab : a ≤ b) (t : unitInterval) :
    (peripheralStandardIntervalTwist n a b).sphere
      (peripheralStandardBlockApproach a b hab t : OnePoint ℂ) =
      peripheralStandardBlockApproach a b hab t :=
  peripheral_standard_model_approach_fixed n a b _
    (peripheral_standard_model_outer_radius a b hab).1
    (peripheral_standard_model_outer_radius a b hab).2.1
    (peripheral_standard_model_outer_radius a b hab).2.2 le_rfl t

/-- The selected inner connector is fixed for an interior finite label. -/
theorem peripheral_standard_block_inner_connector_fixed {n : ℕ} (a b j : Fin (n + 1))
    (hab : a ≤ b) (haj : a ≤ j) (hjb : j ≤ b) (t : unitInterval) :
    (peripheralStandardIntervalTwist n a b).sphere
      (peripheralStandardBlockInnerConnector a b hab j t : OnePoint ℂ) =
      peripheralStandardBlockInnerConnector a b hab j t := by
  change (peripheralStandardIntervalTwist n a b).sphere
    (peripheralModelSegment _ _ t : OnePoint ℂ) = _
  apply peripheral_standard_radial_fixed
  exact Or.inl (peripheral_standard_model_inner_connector_region a b j hab haj hjb t)

/-- Exterior finite stems are fixed pointwise with the small-circle endpoints retained. -/
theorem peripheral_standard_block_exterior_stem_fixed {n : ℕ} (a b j : Fin (n + 1))
    (hj : j < a ∨ b < j) (t : unitInterval) :
    (peripheralStandardIntervalTwist n a b).sphere
      (peripheralStandardBlockExteriorStem j t : OnePoint ℂ) =
      peripheralStandardBlockExteriorStem j t :=
  peripheral_standard_exterior_model_stem_fixed n a b j hj (1 / 8) (by norm_num) t

/-- The outer approach stays in the upper half-plane. -/
theorem peripheral_standard_block_approach_upper {n : ℕ} (a b : Fin (n + 1))
    (hab : a ≤ b) :
    ∀ t, 0 ≤ peripheralStandardHeight n (peripheralStandardBlockApproach a b hab t) := by
  let r := peripheralIntervalOuter (peripheralStandardIntervalRadius a b)
    (peripheralStandardIntervalBaseRadius n a b)
  let x : ℂ := mr_centre + (((n : ℝ) + 20 : ℝ) : ℂ) * Complex.I
  let y : ℂ := peripheralStandardIntervalCenter n a b +
    (((n : ℝ) + 20 : ℝ) : ℂ) * Complex.I
  let z : ℂ := peripheralStandardIntervalCenter n a b + r * Complex.I
  have hx : 0 < x.im := by simp [x, mr_centre]; positivity
  have hy : 0 < y.im := by simp [y, peripheralStandardIntervalCenter]; positivity
  have hz : 0 < z.im := by
    simpa [z, peripheralStandardIntervalCenter] using (peripheral_standard_model_outer_radius a b hab).1
  exact peripheral_path_region_trans (fun v => 0 ≤ peripheralStandardHeight n v)
    (peripheralStandardModelSegment n x y (peripheral_standard_model_segment_upper n x y hx hy))
    (peripheralStandardModelSegment n y z (peripheral_standard_model_segment_upper n y z hy hz))
    (peripheral_standard_segment_upper n x y _ hx.le hy.le)
    (peripheral_standard_segment_upper n y z _ hy.le hz.le)

/-- The annular radial crossing stays in the upper half-plane. -/
theorem peripheral_standard_block_radial_upper {n : ℕ} (a b : Fin (n + 1))
    (hab : a ≤ b) :
    ∀ t, 0 ≤ peripheralStandardHeight n (peripheralStandardBlockRadialPath a b hab t) := by
  change ∀ t, 0 ≤ peripheralStandardHeight n (peripheralStandardModelSegment n _ _ _ t)
  apply peripheral_standard_segment_upper
  · simpa [peripheralStandardIntervalCenter] using (peripheral_standard_model_outer_radius a b hab).1.le
  · simpa [peripheralStandardIntervalCenter] using (peripheral_standard_model_inner_radius a b hab).1.le

/-- Every finite inner connector stays in the upper half-plane. -/
theorem peripheral_standard_block_inner_connector_upper {n : ℕ} (a b : Fin (n + 1))
    (hab : a ≤ b) (j : Fin (n + 1)) :
    ∀ t, 0 ≤ peripheralStandardHeight n (peripheralStandardBlockInnerConnector a b hab j t) := by
  change ∀ t, 0 ≤ peripheralStandardHeight n (peripheralStandardModelSegment n _ _ _ t)
  apply peripheral_standard_segment_upper
  · simpa [peripheralStandardIntervalCenter] using (peripheral_standard_model_inner_radius a b hab).1.le
  · norm_num

/-- Exterior finite stems stay in the upper half-plane. -/
theorem peripheral_standard_block_exterior_stem_upper {n : ℕ} (j : Fin (n + 1)) :
    ∀ t, 0 ≤ peripheralStandardHeight n (peripheralStandardBlockExteriorStem j t) := by
  let x : ℂ := mr_centre + (((n : ℝ) + 20 : ℝ) : ℂ) * Complex.I
  let y : ℂ := (peripheralStandardMark n j : ℂ) +
    (((n : ℝ) + 20 : ℝ) : ℂ) * Complex.I
  let z : ℂ := (peripheralStandardMark n j : ℂ) + ((1 / 8 : ℝ) : ℂ) * Complex.I
  have hx : 0 < x.im := by simp [x, mr_centre]; positivity
  have hy : 0 < y.im := by simp [y]; positivity
  have hz : 0 < z.im := by norm_num [z]
  exact peripheral_path_region_trans (fun v => 0 ≤ peripheralStandardHeight n v)
    (peripheralStandardModelSegment n x y (peripheral_standard_model_segment_upper n x y hx hy))
    (peripheralStandardModelSegment n y z (peripheral_standard_model_segment_upper n y z hy hz))
    (peripheral_standard_segment_upper n x y _ hx.le hy.le)
    (peripheral_standard_segment_upper n y z _ hy.le hz.le)

end HodgeLean.Foundations.Program.G34Native
