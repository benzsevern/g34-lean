module

public import HodgeLean.Foundations.Program.G34Native.PeripheralHurwitzWords
public import HodgeLean.Foundations.Program.G34Native.PeripheralFreeConjugacy

@[expose] public section

/-! # The retained peripheral permutation of a Hurwitz word -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Evaluate the same adjacent swaps as the Hurwitz word, retaining composition order. -/
def peripheralHurwitzPermutation {n : ℕ} : List (PeripheralHurwitzLetter n) → Equiv.Perm (Fin n)
  | [] => Equiv.refl _
  | s :: w => (peripheralHurwitzPermutation w).trans (Equiv.swap s.left s.right)

/-- The word action carries each free generator to the conjugacy class at its
retained permutation index. -/
theorem peripheral_hurwitz_word_conjugacy {n : ℕ} (w : List (PeripheralHurwitzLetter n))
    (j : Fin n) :
    IsConj (FreeGroup.of (peripheralHurwitzPermutation w j))
      (peripheralHurwitzWord w (FreeGroup.of j)) := by
  induction w with
  | nil => exact IsConj.refl _
  | cons s w ih =>
      exact (s.conjugacy (peripheralHurwitzPermutation w j)).trans
        (s.equiv.toMonoidHom.map_isConj ih)

/-- A Hurwitz word retains all peripheral conjugacy classes exactly when its
retained permutation is the identity. -/
theorem peripheral_hurwitz_word_pure_iff {n : ℕ} (w : List (PeripheralHurwitzLetter n)) :
    (∀ j, IsConj (FreeGroup.of j) (peripheralHurwitzWord w (FreeGroup.of j))) ↔
      peripheralHurwitzPermutation w = Equiv.refl _ := by
  constructor
  · intro hc
    apply Equiv.ext
    intro j
    exact (peripheral_free_generators_isConj_iff _ _).mp
      ((peripheral_hurwitz_word_conjugacy w j).trans (hc j).symm)
  · intro hp j
    simpa only [hp, Equiv.refl_apply] using peripheral_hurwitz_word_conjugacy w j

end HodgeLean.Foundations.Program.G34Native
