module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardModelRadialPath
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardExteriorModelStem
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardOuterModelBoundary

@[expose] public section

/-! # Finite model stems with a separate annular portion -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The actual inner radius is positive and lies in the puncture-free gap. -/
theorem peripheral_standard_model_inner_radius {n : ℕ} (a b : Fin (n + 1))
    (hab : a ≤ b) :
    let r := peripheralIntervalInner (peripheralStandardIntervalRadius a b)
      (peripheralStandardIntervalBaseRadius n a b)
    0 < r ∧ peripheralStandardIntervalRadius a b < r ∧
      r < peripheralStandardIntervalRadius a b + 1 := by
  have hm := peripheral_interval_radii (peripheralStandardIntervalRadius a b)
    (peripheralStandardIntervalBaseRadius n a b)
  have hr := peripheral_standard_interval_radius_nonneg a b hab
  exact ⟨lt_of_le_of_lt hr hm.1, hm.1, hm.2.1.trans hm.2.2.1⟩

/-- A straight upper connector from the inner radial endpoint to a small-circle
endpoint. The connector avoids all finite marks and the mark at infinity. -/
def peripheralStandardModelInnerConnector {n : ℕ} (a b : Fin (n + 1))
    (hab : a ≤ b) (j : Fin (n + 1)) :
    Path (peripheralStandardGapTop n a b _
      (peripheral_standard_model_inner_radius a b hab).1.le
      (peripheral_standard_model_inner_radius a b hab).2.1
      (peripheral_standard_model_inner_radius a b hab).2.2)
      (peripheralStandardModelStemPoint n j (1 / 8) (by norm_num)) := by
  let r := peripheralIntervalInner (peripheralStandardIntervalRadius a b)
    (peripheralStandardIntervalBaseRadius n a b)
  let x : ℂ := peripheralStandardIntervalCenter n a b + r * Complex.I
  let y : ℂ := (peripheralStandardMark n j : ℂ) + ((1 / 8 : ℝ) : ℂ) * Complex.I
  have hx : 0 < x.im := by
    simpa [x, peripheralStandardIntervalCenter] using
      (peripheral_standard_model_inner_radius a b hab).1
  have hy : 0 < y.im := by norm_num [y]
  exact peripheralStandardModelSegment n x y
    (peripheral_standard_model_segment_upper n x y hx hy)

/-- The inner connector for an interior label lies in the fixed inner disk. -/
theorem peripheral_standard_model_inner_connector_region {n : ℕ} (a b j : Fin (n + 1))
    (hab : a ≤ b) (haj : a ≤ j) (hjb : j ≤ b) (t : unitInterval) :
    let r := peripheralIntervalInner (peripheralStandardIntervalRadius a b)
      (peripheralStandardIntervalBaseRadius n a b)
    ‖peripheralModelSegment (peripheralStandardIntervalCenter n a b + r * Complex.I)
        ((peripheralStandardMark n j : ℂ) + ((1 / 8 : ℝ) : ℂ) * Complex.I) t -
      peripheralStandardIntervalCenter n a b‖ ≤ r := by
  let r := peripheralIntervalInner (peripheralStandardIntervalRadius a b)
    (peripheralStandardIntervalBaseRadius n a b)
  let m := peripheralStandardIntervalCenter n a b
  let x := m + r * Complex.I
  let y := (peripheralStandardMark n j : ℂ) + ((1 / 8 : ℝ) : ℂ) * Complex.I
  have hr : 0 < r := (peripheral_standard_model_inner_radius a b hab).1
  have hx : x ∈ Metric.closedBall m r := by
    simp [x, Metric.mem_closedBall, dist_eq_norm, abs_of_pos hr]
  have hy : y ∈ Metric.closedBall m r := by
    have hin := peripheral_standard_interval_inside n a b j haj hjb
    have hm := (peripheral_interval_radius_margins (peripheralStandardIntervalRadius a b)
      (peripheralStandardIntervalBaseRadius n a b)).1
    have ht := norm_add_le
      ((peripheralStandardMark n j : ℂ) - m) (((1 / 8 : ℝ) : ℂ) * Complex.I)
    have he : (peripheralStandardMark n j : ℂ) - m + ((1 / 8 : ℝ) : ℂ) * Complex.I = y - m := by
      dsimp [y]; ring
    rw [he] at ht
    norm_num at ht
    rw [Metric.mem_closedBall, dist_eq_norm]
    dsimp [r, m] at ht ⊢
    linarith
  have hc := (convex_closedBall m r) hx hy
    (sub_nonneg.mpr t.property.2) t.property.1 (by ring)
  change ‖peripheralModelSegment x y t - m‖ ≤ r
  simpa only [Metric.mem_closedBall, dist_eq_norm, peripheralModelSegment,
    Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one] using hc

/-- The literal finite stem is the common approach, the radial crossing, and the
inner connector, kept as three separate path portions. Interior-label bounds and
peripheral-class comparisons are separate from this path construction. -/
def peripheralStandardInteriorModelStem {n : ℕ} (a b : Fin (n + 1))
    (hab : a ≤ b) (j : Fin (n + 1)) :
    Path (peripheralStandardExteriorBase n)
      (peripheralStandardModelStemPoint n j (1 / 8) (by norm_num)) :=
  (peripheralStandardModelApproach n a b _
    (peripheral_standard_model_outer_radius a b hab).1
    (peripheral_standard_model_outer_radius a b hab).2.1
    (peripheral_standard_model_outer_radius a b hab).2.2).trans
      ((peripheralStandardModelRadialPath n a b _ _
        (peripheral_standard_model_outer_radius a b hab).1.le
        (peripheral_standard_model_inner_radius a b hab).1.le
        (peripheral_standard_model_outer_radius a b hab).2.1
        (peripheral_standard_model_outer_radius a b hab).2.2
        (peripheral_standard_model_inner_radius a b hab).2.1
        (peripheral_standard_model_inner_radius a b hab).2.2).trans
          (peripheralStandardModelInnerConnector a b hab j))

end HodgeLean.Foundations.Program.G34Native
