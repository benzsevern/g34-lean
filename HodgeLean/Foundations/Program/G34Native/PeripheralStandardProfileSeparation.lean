module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardProfileOrder

@[expose] public section

/-! # Uniqueness of standard finite half-sectors -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Two finite A-half-sectors containing the same profile have the same index. -/
theorem peripheral_standard_profile_AA (n : ℕ) (i j : Fin (n + 2))
    (hi : i.val < n + 1) (hj : j.val < n + 1) (x : ℝ)
    (h1 : peripheralStandardWaist n i < x)
    (h2 : x < peripheralStandardMark n ⟨i.val, hi⟩)
    (h3 : peripheralStandardWaist n j < x)
    (h4 : x < peripheralStandardMark n ⟨j.val, hj⟩) : i = j := by
  apply Fin.ext
  dsimp [peripheralStandardWaist, peripheralStandardMark] at h1 h2 h3 h4
  rcases lt_trichotomy i.val j.val with h | h | h
  · have h' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h
    linarith
  · exact h
  · have h' : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast h
    linarith

/-- Two finite B-half-sectors containing the same profile have the same index. -/
theorem peripheral_standard_profile_BB (n : ℕ) (i j : Fin (n + 2))
    (hi : i.val < n + 1) (hj : j.val < n + 1) (x : ℝ)
    (h1 : peripheralStandardMark n ⟨i.val, hi⟩ < x)
    (h2 : x < peripheralStandardWaist n (finRotate (n + 2) i))
    (h3 : peripheralStandardMark n ⟨j.val, hj⟩ < x)
    (h4 : x < peripheralStandardWaist n (finRotate (n + 2) j)) : i = j := by
  have hri : (finRotate (n + 2) i).val = i.val + 1 := by
    rw [hg_finRotate_val]; split_ifs <;> omega
  have hrj : (finRotate (n + 2) j).val = j.val + 1 := by
    rw [hg_finRotate_val]; split_ifs <;> omega
  apply Fin.ext
  dsimp [peripheralStandardWaist, peripheralStandardMark] at h1 h2 h3 h4
  rw [hri, Nat.cast_add, Nat.cast_one] at h2
  rw [hrj, Nat.cast_add, Nat.cast_one] at h4
  rcases lt_trichotomy i.val j.val with h | h | h
  · have h' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h
    linarith
  · exact h
  · have h' : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast h
    linarith

/-- A finite A-half-sector and a finite B-half-sector have no common profile. -/
theorem peripheral_standard_profile_AB (n : ℕ) (i j : Fin (n + 2))
    (hi : i.val < n + 1) (hj : j.val < n + 1) (x : ℝ)
    (h1 : peripheralStandardWaist n i < x)
    (h2 : x < peripheralStandardMark n ⟨i.val, hi⟩)
    (h3 : peripheralStandardMark n ⟨j.val, hj⟩ < x)
    (h4 : x < peripheralStandardWaist n (finRotate (n + 2) j)) : False := by
  have hrj : (finRotate (n + 2) j).val = j.val + 1 := by
    rw [hg_finRotate_val]; split_ifs <;> omega
  dsimp [peripheralStandardWaist, peripheralStandardMark] at h1 h2 h3 h4
  rw [hrj, Nat.cast_add, Nat.cast_one] at h4
  rcases lt_or_ge j.val i.val with h | h
  · have h' : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast h
    linarith
  · have h' : (i.val : ℝ) ≤ j.val := by exact_mod_cast h
    linarith

#print axioms peripheral_standard_profile_AA
#print axioms peripheral_standard_profile_BB
#print axioms peripheral_standard_profile_AB
end HodgeLean.Foundations.Program.G34Native
