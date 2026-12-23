module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardTriangles

@[expose] public section

/-! # Order of profiles in the standard fan at arbitrary rank -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Each finite sector is bounded by its two adjacent arc profiles. -/
theorem peripheral_standard_profile_order (n : ℕ) (i : Fin (n + 2))
    (hi : i.val < n + 1) :
    peripheralStandardWaist n i < peripheralStandardMark n ⟨i.val, hi⟩ ∧
      peripheralStandardMark n ⟨i.val, hi⟩ <
        peripheralStandardWaist n (finRotate (n + 2) i) := by
  have hrot : (finRotate (n + 2) i).val = i.val + 1 := by
    rw [hg_finRotate_val]
    split_ifs <;> omega
  dsimp [peripheralStandardWaist, peripheralStandardMark]
  rw [hrot, Nat.cast_add, Nat.cast_one]
  constructor <;> linarith

/-- All arc profiles lie in the diamond of radius `(n + 1) / 2`. -/
theorem peripheral_standard_waist_bound (n : ℕ) (i : Fin (n + 2)) :
    |peripheralStandardWaist n i + 11 / 2| ≤ ((n : ℝ) + 1) / 2 := by
  have hi : (i.val : ℝ) ≤ (n : ℝ) + 1 := by
    exact_mod_cast (show i.val ≤ n + 1 by omega)
  have hi0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
  rw [abs_le]
  dsimp [peripheralStandardWaist]
  constructor <;> linarith

/-- Every finite mark lies strictly inside the two outer arc profiles. -/
theorem peripheral_standard_mark_bound (n : ℕ) (i : Fin (n + 1)) :
    |peripheralStandardMark n i + 11 / 2| < ((n : ℝ) + 1) / 2 := by
  have hi : (i.val : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show i.val ≤ n by omega)
  have hi0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
  rw [abs_lt]
  dsimp [peripheralStandardMark]
  constructor <;> linarith

#print axioms peripheral_standard_profile_order
#print axioms peripheral_standard_waist_bound
#print axioms peripheral_standard_mark_bound
end HodgeLean.Foundations.Program.G34Native
