module

public import HodgeLean.Foundations.Program.G34Native.PeripheralHurwitzPairWords

@[expose] public section

/-! # The literal natural-index permutation of retained Hurwitz pairs -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Swapping finite indices commutes with retaining their natural values. -/
theorem peripheral_fin_swap_val {n : ℕ} (a b j : Fin n) :
    (Equiv.swap a b j).val = Equiv.swap a.val b.val j.val := by
  by_cases hja : j = a
  · subst j
    simp
  · by_cases hjb : j = b
    · subst j
      simp
    · rw [Equiv.swap_apply_of_ne_of_ne hja hjb,
        Equiv.swap_apply_of_ne_of_ne (by exact fun h => hja (Fin.ext h))
          (by exact fun h => hjb (Fin.ext h))]

/-- Every retained finite index has the literal previously specified permutation. -/
theorem peripheral_hurwitz_pair_word_index {n : ℕ} (w : List (PeripheralHurwitzLetter n))
    (j : Fin n) :
    (peripheralHurwitzPairWord w).2 j.val = (peripheralHurwitzPermutation w j).val := by
  induction w with
  | nil => rfl
  | cons e w ih =>
      change Equiv.swap e.left.val e.right.val ((peripheralHurwitzPairWord w).2 j.val) =
        (Equiv.swap e.left e.right (peripheralHurwitzPermutation w j)).val
      rw [ih, peripheral_fin_swap_val]

/-- Natural indices outside the retained finite range are fixed by the whole word. -/
theorem peripheral_hurwitz_pair_word_outside {n : ℕ} (w : List (PeripheralHurwitzLetter n))
    (j : ℕ) (hj : n ≤ j) : (peripheralHurwitzPairWord w).2 j = j := by
  induction w with
  | nil => rfl
  | cons e w ih =>
      change Equiv.swap e.left.val e.right.val ((peripheralHurwitzPairWord w).2 j) = j
      rw [ih]
      exact Equiv.swap_apply_of_ne_of_ne (by have := e.left.isLt; omega)
        (by have := e.right.isLt; omega)

/-- Identity of the finite peripheral permutation retains identity on all natural indices. -/
theorem peripheral_hurwitz_pair_word_pure {n : ℕ} (w : List (PeripheralHurwitzLetter n))
    (hp : peripheralHurwitzPermutation w = Equiv.refl _) :
    (peripheralHurwitzPairWord w).2 = 1 := by
  apply Equiv.ext
  intro j
  change (peripheralHurwitzPairWord w).2 j = j
  by_cases hj : j < n
  · have h := peripheral_hurwitz_pair_word_index w ⟨j, hj⟩
    simpa only [hp, Equiv.refl_apply] using h
  · exact peripheral_hurwitz_pair_word_outside w j (by omega)

end HodgeLean.Foundations.Program.G34Native
