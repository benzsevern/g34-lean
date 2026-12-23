module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardMarks

@[expose] public section

/-! # Separating a consecutive block of actual standard marks -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The actual Euclidean midpoint of the two finite endpoint marks. -/
def peripheralStandardIntervalCenter (n : ℕ) (a b : Fin (n + 1)) : ℂ :=
  (((peripheralStandardMark n a + peripheralStandardMark n b) / 2 : ℝ) : ℂ)

/-- Half the distance between the two endpoint marks. -/
def peripheralStandardIntervalRadius {n : ℕ} (a b : Fin (n + 1)) : ℝ :=
  ((b.val : ℝ) - (a.val : ℝ)) / 2

/-- Endpoint-centered distances retain the literal integer spacing of the marks. -/
theorem peripheral_standard_interval_distance (n : ℕ) (a b j : Fin (n + 1)) :
    ‖(peripheralStandardMark n j : ℂ) - peripheralStandardIntervalCenter n a b‖ =
      |(j.val : ℝ) - ((a.val : ℝ) + (b.val : ℝ)) / 2| := by
  have heq : (peripheralStandardMark n j : ℂ) - peripheralStandardIntervalCenter n a b =
      (((j.val : ℝ) - ((a.val : ℝ) + (b.val : ℝ)) / 2 : ℝ) : ℂ) := by
    unfold peripheralStandardIntervalCenter peripheralStandardMark
    push_cast
    ring
  rw [heq, Complex.norm_real, Real.norm_eq_abs]

end HodgeLean.Foundations.Program.G34Native
