module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardSmallModelCircles

@[expose] public section

/-! # The retained finite small-circle endpoints are fixed -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Pointwise fixation of the small circle retains its upper endpoint. -/
theorem peripheral_standard_small_point_fixed (n : ℕ) (a b j : Fin (n + 1)) :
    (peripheralStandardIntervalTwist n a b).punctured (peripheralStandardSmallPoint n j) =
      peripheralStandardSmallPoint n j := by
  apply Subtype.ext
  change (peripheralStandardIntervalTwist n a b).sphere (peripheralStandardSmallPoint n j : OnePoint ℂ) = _
  simpa only [Path.source] using peripheral_standard_small_circle_fixed n a b j 0

end HodgeLean.Foundations.Program.G34Native
