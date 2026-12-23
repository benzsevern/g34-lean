module

public import HodgeLean.Foundations.Program.G34Native.PeripheralIntervalActions

@[expose] public section

/-! # Composition of consecutive interval words -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Concatenating interval words retains the head-after-tail composition order. -/
theorem peripheral_action_word_append {A : Type} [Group A] {r : ℕ}
    {δ : Fin r → A} (u v : List (PeripheralIntervalAction δ)) :
    peripheralActionWord (u ++ v) = (peripheralActionWord u).comp (peripheralActionWord v) := by
  induction u with
  | nil => rfl
  | cons s u ih =>
      simp only [List.cons_append, peripheralActionWord, ih, MonoidHom.comp_assoc]

end HodgeLean.Foundations.Program.G34Native
