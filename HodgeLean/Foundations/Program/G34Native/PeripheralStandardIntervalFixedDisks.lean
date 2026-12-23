module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardIntervalTwist

@[expose] public section

/-! # Fixed neighborhoods of every finite standard puncture -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The selected annular band leaves a quarter-unit margin at both ends of the unit gap. -/
theorem peripheral_interval_radius_margins (R t : ℝ) :
    R + 1 / 4 ≤ peripheralIntervalInner R t ∧
      peripheralIntervalOuter R t ≤ R + 3 / 4 := by
  unfold peripheralIntervalInner peripheralIntervalOuter
  split_ifs <;> constructor <;> linarith

/-- Every point in the closed eighth-unit disk around a finite mark lies in one
of the two pointwise fixed complementary regions of the selected annulus. -/
theorem peripheral_standard_interval_disk_region (n : ℕ) (a b j : Fin (n + 1))
    (z : ℂ) (hz : ‖z - (peripheralStandardMark n j : ℂ)‖ ≤ (1 / 8 : ℝ)) :
    ‖z - peripheralStandardIntervalCenter n a b‖ ≤
        peripheralIntervalInner (peripheralStandardIntervalRadius a b)
          (peripheralStandardIntervalBaseRadius n a b) ∨
      peripheralIntervalOuter (peripheralStandardIntervalRadius a b)
          (peripheralStandardIntervalBaseRadius n a b) ≤
        ‖z - peripheralStandardIntervalCenter n a b‖ := by
  have hm := peripheral_interval_radius_margins (peripheralStandardIntervalRadius a b)
    (peripheralStandardIntervalBaseRadius n a b)
  by_cases hj : a ≤ j ∧ j ≤ b
  · left
    have hin := peripheral_standard_interval_inside n a b j hj.1 hj.2
    have ht := norm_add_le (z - (peripheralStandardMark n j : ℂ))
      ((peripheralStandardMark n j : ℂ) - peripheralStandardIntervalCenter n a b)
    rw [sub_add_sub_cancel] at ht
    linarith
  · right
    have hout := peripheral_standard_interval_outside n a b j (by omega)
    have ht := norm_add_le ((peripheralStandardMark n j : ℂ) - z)
      (z - peripheralStandardIntervalCenter n a b)
    rw [sub_add_sub_cancel] at ht
    rw [norm_sub_rev (peripheralStandardMark n j : ℂ) z] at ht
    linarith

/-- The actual standard sphere twist fixes an entire eighth-unit disk around
every finite puncture, retaining its literal sphere point.
Source: Farb–Margalit, A Primer on Mapping Class Groups, §3.1, annular support. -/
theorem peripheral_standard_interval_twist_fixed_disk (n : ℕ) (a b j : Fin (n + 1))
    (z : ℂ) (hz : ‖z - (peripheralStandardMark n j : ℂ)‖ ≤ (1 / 8 : ℝ)) :
    (peripheralStandardIntervalTwist n a b).sphere (z : OnePoint ℂ) = z := by
  apply (peripheralStandardIntervalCoordinate n a b).injective
  rw [peripheral_standard_interval_twist_coordinate,
    peripheral_standard_interval_coordinate_coe]
  change ((peripheralRadialHomeomorph _ _) (z - peripheralStandardIntervalCenter n a b) : OnePoint ℂ) = _
  rw [peripheral_annulus_plane_fixed (peripheral_interval_radii _ _).2.1 _
    (peripheral_standard_interval_disk_region n a b j z hz)]

end HodgeLean.Foundations.Program.G34Native
