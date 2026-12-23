module

public import HodgeLean.Foundations.Program.G34Native.PeripheralThreeStates

@[expose] public section

/-! # Exact signed coding of every Hurwitz word on three free generators -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The two actual adjacent automorphisms, in retained index order. -/
def peripheralThreeLeft : MulAut (FreeGroup (Fin 3)) :=
  peripheralHurwitzEquiv 0 1 (by decide)

def peripheralThreeRight : MulAut (FreeGroup (Fin 3)) :=
  peripheralHurwitzEquiv 1 2 (by decide)

/-- Keep both the choice of adjacent pair and the sign of the actual letter. -/
def peripheralThreeLetterCode (s : PeripheralHurwitzLetter 3) : Bool × Bool :=
  (decide (s.left.val = 1), s.negative)

/-- These are the only two adjacent pairs on three free generators. -/
theorem peripheral_three_hurwitz_indices (s : PeripheralHurwitzLetter 3) :
    (s.left = 0 ∧ s.right = 1) ∨ (s.left = 1 ∧ s.right = 2) := by
  have ha := s.adjacent
  by_cases hl : s.left.val = 0
  · left
    constructor <;> apply Fin.ext <;> dsimp <;> omega
  · right
    constructor <;> apply Fin.ext <;> dsimp <;> omega

/-- The signed code evaluates to the very same actual free-group automorphism. -/
theorem peripheral_three_letter_code_equiv (s : PeripheralHurwitzLetter 3) :
    (if (peripheralThreeLetterCode s).2 then
      (if (peripheralThreeLetterCode s).1 then peripheralThreeRight else peripheralThreeLeft)⁻¹
    else (if (peripheralThreeLetterCode s).1 then peripheralThreeRight else peripheralThreeLeft)) =
      s.equiv := by
  rcases peripheral_three_hurwitz_indices s with ⟨hl, hr⟩ | ⟨hl, hr⟩
  all_goals simp [peripheralThreeLetterCode, hl, hr, peripheralThreeLeft,
    peripheralThreeRight, PeripheralHurwitzLetter.equiv]
  all_goals cases s.negative <;> rfl

/-- The same code retains the literal swap of peripheral indices. -/
theorem peripheral_three_letter_code_swap (s : PeripheralHurwitzLetter 3) :
    (if (peripheralThreeLetterCode s).1 then Equiv.swap (1 : Fin 3) 2 else Equiv.swap 0 1) =
      Equiv.swap s.left s.right := by
  rcases peripheral_three_hurwitz_indices s with ⟨hl, hr⟩ | ⟨hl, hr⟩
  all_goals simp [peripheralThreeLetterCode, hl, hr]

/-- Coding retains the entire signed word action at every group element. -/
theorem peripheral_three_word_code_value (w : List (PeripheralHurwitzLetter 3))
    (x : FreeGroup (Fin 3)) :
    peripheralThreeWordValue peripheralThreeLeft peripheralThreeRight
      (w.map peripheralThreeLetterCode) x = peripheralHurwitzWord w x := by
  induction w with
  | nil => rfl
  | cons s w ih =>
      simp only [List.map_cons, peripheralThreeWordValue]
      rw [peripheral_three_letter_code_equiv]
      change s.equiv (peripheralThreeWordValue peripheralThreeLeft peripheralThreeRight
        (w.map peripheralThreeLetterCode) x) = s.equiv (peripheralHurwitzWord w x)
      rw [ih]

/-- The section state retains the same peripheral permutation as the original word. -/
theorem peripheral_three_word_code_permutation (w : List (PeripheralHurwitzLetter 3)) :
    (peripheralThreeWordState (w.map peripheralThreeLetterCode)).permutation =
      peripheralHurwitzPermutation w := by
  induction w with
  | nil => rfl
  | cons s w ih =>
      rw [List.map_cons, peripheralThreeWordState, peripheral_three_state_permutation_step,
        ih, peripheral_three_letter_code_swap]
      rfl

end HodgeLean.Foundations.Program.G34Native
