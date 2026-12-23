module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardIntervalGeometry

@[expose] public section

/-! # The unit radial gap around a consecutive standard block -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Every mark in the ordered block lies in its endpoint-centered disk. -/
theorem peripheral_standard_interval_inside (n : ℕ) (a b : Fin (n + 1))
    (j : Fin (n + 1)) (ha : a ≤ j) (hb : j ≤ b) :
    ‖(peripheralStandardMark n j : ℂ) - peripheralStandardIntervalCenter n a b‖ ≤
      peripheralStandardIntervalRadius a b := by
  rw [peripheral_standard_interval_distance]
  have ha' : (a.val : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast ha
  have hb' : (j.val : ℝ) ≤ (b.val : ℝ) := by exact_mod_cast hb
  unfold peripheralStandardIntervalRadius
  rw [abs_le]
  constructor <;> linarith

/-- Every finite mark outside the ordered block is at least one unit beyond its disk. -/
theorem peripheral_standard_interval_outside (n : ℕ) (a b : Fin (n + 1))
    (j : Fin (n + 1)) (hj : j < a ∨ b < j) :
    peripheralStandardIntervalRadius a b + 1 ≤
      ‖(peripheralStandardMark n j : ℂ) - peripheralStandardIntervalCenter n a b‖ := by
  rw [peripheral_standard_interval_distance]
  unfold peripheralStandardIntervalRadius
  rcases hj with hj | hj
  · have h : (j.val : ℝ) + 1 ≤ (a.val : ℝ) := by
      exact_mod_cast (show j.val + 1 ≤ a.val by omega)
    calc
      _ ≤ -((j.val : ℝ) - ((a.val : ℝ) + (b.val : ℝ)) / 2) := by linarith
      _ ≤ _ := neg_le_abs _
  · have h : (b.val : ℝ) + 1 ≤ (j.val : ℝ) := by
      exact_mod_cast (show b.val + 1 ≤ j.val by omega)
    calc
      _ ≤ (j.val : ℝ) - ((a.val : ℝ) + (b.val : ℝ)) / 2 := by linarith
      _ ≤ _ := le_abs_self _

end HodgeLean.Foundations.Program.G34Native
