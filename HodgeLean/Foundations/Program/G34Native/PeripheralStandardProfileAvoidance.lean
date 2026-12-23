module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardProfileOrder

@[expose] public section

/-! # Finite open half-sectors avoid all edge profiles -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- An A-half-sector contains no finite mark profile and no arc profile. -/
theorem peripheral_standard_profile_A_avoid (n : ℕ) (i : Fin (n + 2))
    (hi : i.val < n + 1) (x : ℝ)
    (hlo : peripheralStandardWaist n i < x)
    (hhi : x < peripheralStandardMark n ⟨i.val, hi⟩) :
    (∀ j : Fin (n + 1), x ≠ peripheralStandardMark n j) ∧
      ∀ j : Fin (n + 2), x ≠ peripheralStandardWaist n j := by
  constructor
  · intro j heq
    rw [heq] at hlo hhi
    dsimp [peripheralStandardWaist, peripheralStandardMark] at hlo hhi
    rcases lt_or_ge j.val i.val with h | h
    · have h' : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast h
      linarith
    · have h' : (i.val : ℝ) ≤ j.val := by exact_mod_cast h
      linarith
  · intro j heq
    rw [heq] at hlo hhi
    dsimp [peripheralStandardWaist, peripheralStandardMark] at hlo hhi
    rcases lt_or_ge i.val j.val with h | h
    · have h' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h
      linarith
    · have h' : (j.val : ℝ) ≤ i.val := by exact_mod_cast h
      linarith

/-- A B-half-sector contains no finite mark profile and no arc profile. -/
theorem peripheral_standard_profile_B_avoid (n : ℕ) (i : Fin (n + 2))
    (hi : i.val < n + 1) (x : ℝ)
    (hlo : peripheralStandardMark n ⟨i.val, hi⟩ < x)
    (hhi : x < peripheralStandardWaist n (finRotate (n + 2) i)) :
    (∀ j : Fin (n + 1), x ≠ peripheralStandardMark n j) ∧
      ∀ j : Fin (n + 2), x ≠ peripheralStandardWaist n j := by
  have hrot : (finRotate (n + 2) i).val = i.val + 1 := by
    rw [hg_finRotate_val]; split_ifs <;> omega
  constructor
  · intro j heq
    rw [heq] at hlo hhi
    dsimp [peripheralStandardWaist, peripheralStandardMark] at hlo hhi
    rw [hrot, Nat.cast_add, Nat.cast_one] at hhi
    rcases lt_or_ge i.val j.val with h | h
    · have h' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h
      linarith
    · have h' : (j.val : ℝ) ≤ i.val := by exact_mod_cast h
      linarith
  · intro j heq
    rw [heq] at hlo hhi
    dsimp [peripheralStandardWaist, peripheralStandardMark] at hlo hhi
    rw [hrot, Nat.cast_add, Nat.cast_one] at hhi
    rcases lt_or_ge i.val j.val with h | h
    · have h' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h
      linarith
    · have h' : (j.val : ℝ) ≤ i.val := by exact_mod_cast h
      linarith

#print axioms peripheral_standard_profile_A_avoid
#print axioms peripheral_standard_profile_B_avoid
end HodgeLean.Foundations.Program.G34Native
