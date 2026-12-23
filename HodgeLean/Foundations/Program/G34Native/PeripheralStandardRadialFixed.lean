module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardIntervalFixedDisks

@[expose] public section

/-! # Fixed points in the two complementary radial regions -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The sphere twist fixes both complementary radial regions in literal coordinates. -/
theorem peripheral_standard_radial_fixed (n : ℕ) (a b : Fin (n + 1)) (z : ℂ)
    (hz : ‖z - peripheralStandardIntervalCenter n a b‖ ≤
        peripheralIntervalInner (peripheralStandardIntervalRadius a b)
          (peripheralStandardIntervalBaseRadius n a b) ∨
      peripheralIntervalOuter (peripheralStandardIntervalRadius a b)
        (peripheralStandardIntervalBaseRadius n a b) ≤
        ‖z - peripheralStandardIntervalCenter n a b‖) :
    (peripheralStandardIntervalTwist n a b).sphere (z : OnePoint ℂ) = z := by
  apply (peripheralStandardIntervalCoordinate n a b).injective
  rw [peripheral_standard_interval_twist_coordinate, peripheral_standard_interval_coordinate_coe]
  change ((peripheralRadialHomeomorph _ _) (z - peripheralStandardIntervalCenter n a b) : OnePoint ℂ) = _
  rw [peripheral_annulus_plane_fixed (peripheral_interval_radii _ _).2.1 _ hz]

end HodgeLean.Foundations.Program.G34Native
