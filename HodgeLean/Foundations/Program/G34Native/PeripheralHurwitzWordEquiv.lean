module

public import HodgeLean.Foundations.Program.G34Native.PeripheralHurwitzWords

@[expose] public section

/-! # Actual automorphisms of signed Hurwitz words -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Retain the actual automorphism of the signed word, in head-after-tail order. -/
def peripheralHurwitzWordEquiv {n : ℕ} (w : List (PeripheralHurwitzLetter n)) :
    MulAut (FreeGroup (Fin n)) := (w.map (fun s => s.equiv)).prod

/-- The head acts after the actual tail automorphism. -/
theorem peripheral_hurwitz_word_equiv_cons {n : ℕ} (s : PeripheralHurwitzLetter n)
    (w : List (PeripheralHurwitzLetter n)) :
    peripheralHurwitzWordEquiv (s :: w) = s.equiv * peripheralHurwitzWordEquiv w := rfl

/-- The actual automorphism retains the literal previously specified word homomorphism. -/
theorem peripheral_hurwitz_word_equiv_hom {n : ℕ} (w : List (PeripheralHurwitzLetter n)) :
    (peripheralHurwitzWordEquiv w).toMonoidHom = peripheralHurwitzWord w := by
  induction w with
  | nil => rfl
  | cons s w ih =>
      change s.equiv.toMonoidHom.comp (peripheralHurwitzWordEquiv w).toMonoidHom =
        s.equiv.toMonoidHom.comp (peripheralHurwitzWord w)
      rw [ih]

/-- Concatenation retains the product of the actual automorphisms. -/
theorem peripheral_hurwitz_word_equiv_append {n : ℕ}
    (u v : List (PeripheralHurwitzLetter n)) :
    peripheralHurwitzWordEquiv (u ++ v) = peripheralHurwitzWordEquiv u * peripheralHurwitzWordEquiv v := by
  simp only [peripheralHurwitzWordEquiv, List.map_append, List.prod_append]

end HodgeLean.Foundations.Program.G34Native
