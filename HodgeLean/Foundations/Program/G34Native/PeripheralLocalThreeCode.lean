module

public import HodgeLean.Foundations.Program.G34Native.PeripheralLocalThreeStates

@[expose] public section

/-! # Signed coding of a retained three-index block in arbitrary free rank -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Retain the choice of pair at the shared index, together with the actual sign. -/
def peripheralLocalThreeLetterCode {n : ℕ} (b : Fin n) (s : PeripheralHurwitzLetter n) :
    Bool × Bool := (decide (s.left = b), s.negative)

/-- The local code evaluates to the same actual automorphism at the chosen indices. -/
theorem peripheral_local_three_letter_equiv {n : ℕ} (a b c : Fin n)
    (hab : a ≠ b) (hbc : b ≠ c) (s : PeripheralHurwitzLetter n)
    (hs : (s.left = a ∧ s.right = b) ∨ (s.left = b ∧ s.right = c)) :
    (if (peripheralLocalThreeLetterCode b s).2 then
      (if (peripheralLocalThreeLetterCode b s).1 then peripheralHurwitzEquiv b c hbc
        else peripheralHurwitzEquiv a b hab)⁻¹
    else (if (peripheralLocalThreeLetterCode b s).1 then peripheralHurwitzEquiv b c hbc
      else peripheralHurwitzEquiv a b hab)) = s.equiv := by
  rcases hs with ⟨hl, hr⟩ | ⟨hl, hr⟩
  all_goals simp [peripheralLocalThreeLetterCode, hl, hr, hab, PeripheralHurwitzLetter.equiv]
  all_goals cases s.negative <;> rfl

/-- The local code retains the actual ambient swap, without identifying any other indices. -/
theorem peripheral_local_three_letter_swap {n : ℕ} (a b c : Fin n)
    (hab : a ≠ b) (s : PeripheralHurwitzLetter n)
    (hs : (s.left = a ∧ s.right = b) ∨ (s.left = b ∧ s.right = c)) :
    (if (peripheralLocalThreeLetterCode b s).1 then Equiv.swap b c else Equiv.swap a b) =
      Equiv.swap s.left s.right := by
  rcases hs with ⟨hl, hr⟩ | ⟨hl, hr⟩
  all_goals simp [peripheralLocalThreeLetterCode, hl, hr, hab]

/-- The entire coded word retains its actual action at arbitrary ambient rank. -/
theorem peripheral_local_three_word_value {n : ℕ} (a b c : Fin n)
    (hab : a ≠ b) (hbc : b ≠ c) (w : List (PeripheralHurwitzLetter n))
    (hw : ∀ s ∈ w, (s.left = a ∧ s.right = b) ∨ (s.left = b ∧ s.right = c))
    (x : FreeGroup (Fin n)) :
    peripheralThreeWordValue (peripheralHurwitzEquiv a b hab) (peripheralHurwitzEquiv b c hbc)
      (w.map (peripheralLocalThreeLetterCode b)) x = peripheralHurwitzWord w x := by
  revert hw
  induction w with
  | nil => intro _; rfl
  | cons s w ih =>
      intro hw
      simp only [List.map_cons, peripheralThreeWordValue]
      rw [peripheral_local_three_letter_equiv a b c hab hbc s (hw s (by simp))]
      change s.equiv (peripheralThreeWordValue (peripheralHurwitzEquiv a b hab)
        (peripheralHurwitzEquiv b c hbc) (w.map (peripheralLocalThreeLetterCode b)) x) =
          s.equiv (peripheralHurwitzWord w x)
      rw [ih (fun t ht => hw t (by simp [ht]))]

/-- The section state retains the literal permutation on all ambient indices. -/
theorem peripheral_local_three_word_permutation {n : ℕ} (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (w : List (PeripheralHurwitzLetter n))
    (hw : ∀ s ∈ w, (s.left = a ∧ s.right = b) ∨ (s.left = b ∧ s.right = c)) :
    (peripheralThreeWordState (w.map (peripheralLocalThreeLetterCode b))).value
      (Equiv.swap a b) (Equiv.swap b c) = peripheralHurwitzPermutation w := by
  revert hw
  induction w with
  | nil => intro _; rfl
  | cons s w ih =>
      intro hw
      rw [List.map_cons, peripheralThreeWordState,
        peripheral_local_three_state_step a b c hab hac hbc,
        ih (fun t ht => hw t (by simp [ht])),
        peripheral_local_three_letter_swap a b c hab s (hw s (by simp))]
      rfl

end HodgeLean.Foundations.Program.G34Native
