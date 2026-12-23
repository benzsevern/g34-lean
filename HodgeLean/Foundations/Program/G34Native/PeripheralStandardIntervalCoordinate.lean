module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardIntervalGeometry
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardPaths

@[expose] public section

/-! # The actual endpoint-centered coordinate on the standard sphere -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Translate the midpoint of the two finite endpoint marks to zero and retain infinity. -/
def peripheralStandardIntervalCoordinate (n : ℕ) (a b : Fin (n + 1)) :
    OnePoint ℂ ≃ₜ OnePoint ℂ :=
  (Homeomorph.addRight (-peripheralStandardIntervalCenter n a b)).onePointCongr

/-- The retained coordinate is literal complex subtraction on every finite point. -/
theorem peripheral_standard_interval_coordinate_coe (n : ℕ) (a b : Fin (n + 1)) (z : ℂ) :
    peripheralStandardIntervalCoordinate n a b (z : OnePoint ℂ) =
      ((z - peripheralStandardIntervalCenter n a b : ℂ) : OnePoint ℂ) := rfl

/-- Centering the finite block retains the puncture at infinity. -/
theorem peripheral_standard_interval_coordinate_infty (n : ℕ) (a b : Fin (n + 1)) :
    peripheralStandardIntervalCoordinate n a b OnePoint.infty = OnePoint.infty := rfl

end HodgeLean.Foundations.Program.G34Native
