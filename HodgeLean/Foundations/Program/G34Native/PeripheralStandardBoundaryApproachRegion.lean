module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardPathHeights
public import HodgeLean.Foundations.Program.G34Native.PeripheralPathRegion

@[expose] public section

/-! # The upper region containing the full transported approach -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The original-base connector followed by the model approach stays in the
weak upper half-plane, independently of whether the connector crosses the twist. -/
theorem peripheral_standard_boundary_approach_upper (n : ℕ) (a b : Fin (n + 1))
    (r : ℝ) (hr : 0 < r) (hin : peripheralStandardIntervalRadius a b < r)
    (hout : r < peripheralStandardIntervalRadius a b + 1) :
    ∀ t, 0 ≤ peripheralStandardHeight n
      (((peripheralStandardExteriorBasePath n).trans
        (peripheralStandardModelApproach n a b r hr hin hout)) t) := by
  refine peripheral_path_region_trans (fun v => 0 ≤ peripheralStandardHeight n v)
    (peripheralStandardExteriorBasePath n)
    (peripheralStandardModelApproach n a b r hr hin hout) ?_ ?_
  · intro t
    rw [peripheral_standard_base_connector_height]
    have ht := t.property.1
    positivity
  · let x : ℂ := mr_centre + (((n : ℝ) + 20 : ℝ) : ℂ) * Complex.I
    let y : ℂ := peripheralStandardIntervalCenter n a b +
      (((n : ℝ) + 20 : ℝ) : ℂ) * Complex.I
    let z : ℂ := peripheralStandardIntervalCenter n a b + r * Complex.I
    have hx : 0 < x.im := by simp [x, mr_centre]; positivity
    have hy : 0 < y.im := by simp [y, peripheralStandardIntervalCenter]; positivity
    have hz : 0 < z.im := by simpa [z, peripheralStandardIntervalCenter] using hr
    have hs (v w : ℂ) (hv : 0 ≤ v.im) (hw : 0 ≤ w.im)
        (h : ∀ t, (peripheralModelSegment v w t : OnePoint ℂ) ∉
          Set.range (peripheralStandardBranch n)) :
        ∀ t, 0 ≤ peripheralStandardHeight n (peripheralStandardModelSegment n v w h t) := by
      intro t
      rw [peripheral_standard_segment_height]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) hv)
        (mul_nonneg t.property.1 hw)
    exact peripheral_path_region_trans
      (fun v => 0 ≤ peripheralStandardHeight n v)
      (peripheralStandardModelSegment n x y
        (peripheral_standard_model_segment_upper n x y hx hy))
      (peripheralStandardModelSegment n y z
        (peripheral_standard_model_segment_upper n y z hy hz))
      (hs x y hx.le hy.le _) (hs y z hy.le hz.le _)

end HodgeLean.Foundations.Program.G34Native
