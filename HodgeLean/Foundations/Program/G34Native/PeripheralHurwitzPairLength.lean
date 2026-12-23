module

public import HodgeLean.Foundations.Program.G34Native.PeripheralHurwitzWords
public import HodgeLean.Foundations.Program.G34Native.PeripheralHurwitzLength

@[expose] public section

/-! # The exact two-image contribution to a Hurwitz length change -/
set_option maxHeartbeats 400000
noncomputable section
open scoped BigOperators
namespace HodgeLean.Foundations.Program.G34Native

/-- Changing two entries retains the sum of every other entry exactly. -/
theorem peripheral_pair_sum_change {ι : Type} [Fintype ι] [DecidableEq ι]
    (f g : ι → ℕ) (a b : ι) (hab : a ≠ b)
    (h : ∀ j, j ≠ a → j ≠ b → f j = g j) :
    (∑ j, f j) + g a + g b = (∑ j, g j) + f a + f b := by
  have he : ∑ j ∈ (Finset.univ.erase a).erase b, f j =
      ∑ j ∈ (Finset.univ.erase a).erase b, g j := by
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
    exact h j hj.2 hj.1
  have hf := Finset.sum_erase_add (Finset.univ.erase a) f
    (by simp [hab.symm] : b ∈ Finset.univ.erase a)
  have hg := Finset.sum_erase_add (Finset.univ.erase a) g
    (by simp [hab.symm] : b ∈ Finset.univ.erase a)
  have hfa := Finset.sum_erase_add Finset.univ f (Finset.mem_univ a)
  have hga := Finset.sum_erase_add Finset.univ g (Finset.mem_univ a)
  omega

/-- The contribution outside the adjacent pair cancels for either signed move. -/
theorem peripheral_hurwitz_pair_length {n : ℕ}
    (β : FreeGroup (Fin n) ≃* FreeGroup (Fin n)) (s : PeripheralHurwitzLetter n) :
    peripheralHurwitzLength (s.equiv.trans β).toMonoidHom +
        FreeGroup.norm (β (FreeGroup.of s.left)) +
        FreeGroup.norm (β (FreeGroup.of s.right)) =
      peripheralHurwitzLength β.toMonoidHom +
        FreeGroup.norm (β (s.equiv (FreeGroup.of s.left))) +
        FreeGroup.norm (β (s.equiv (FreeGroup.of s.right))) := by
  have hab : s.left ≠ s.right := by
    intro h
    have hv := congrArg Fin.val h
    have ha := s.adjacent
    omega
  unfold peripheralHurwitzLength
  change (∑ j, FreeGroup.norm (β (s.equiv (FreeGroup.of j)))) + _ + _ = _
  apply peripheral_pair_sum_change
    (fun j => FreeGroup.norm (β (s.equiv (FreeGroup.of j))))
    (fun j => FreeGroup.norm (β (FreeGroup.of j))) s.left s.right hab
  intro j hja hjb
  change FreeGroup.norm (β (s.equiv (FreeGroup.of j))) = _
  have hj : s.equiv (FreeGroup.of j) = FreeGroup.of j := by
    unfold PeripheralHurwitzLetter.equiv
    split
    · change peripheralHurwitzInvHom s.left s.right (FreeGroup.of j) = _
      simp only [peripheralHurwitzInvHom, FreeGroup.lift_apply_of, hja, hjb, ite_false]
    · change peripheralHurwitzHom s.left s.right (FreeGroup.of j) = _
      simp only [peripheralHurwitzHom, FreeGroup.lift_apply_of, hja, hjb, ite_false]
  rw [hj]

/-- Strict descent is exactly the shortening of one explicit conjugated image.
Source: Artin, Theory of Braids, Annals of Mathematics 48 (1947), pp. 114–115. -/
theorem peripheral_hurwitz_pair_shortening {n : ℕ}
    (β : FreeGroup (Fin n) ≃* FreeGroup (Fin n)) (s : PeripheralHurwitzLetter n) :
    peripheralHurwitzLength (s.equiv.trans β).toMonoidHom <
        peripheralHurwitzLength β.toMonoidHom ↔
      if s.negative then
        FreeGroup.norm ((β (FreeGroup.of s.left))⁻¹ *
          β (FreeGroup.of s.right) * β (FreeGroup.of s.left)) <
          FreeGroup.norm (β (FreeGroup.of s.right))
      else
        FreeGroup.norm (β (FreeGroup.of s.right) *
          β (FreeGroup.of s.left) * (β (FreeGroup.of s.right))⁻¹) <
          FreeGroup.norm (β (FreeGroup.of s.left)) := by
  have hab : s.left ≠ s.right := by
    intro h
    have hv := congrArg Fin.val h
    have ha := s.adjacent
    omega
  have hp := peripheral_hurwitz_pair_length β s
  cases hn : s.negative
  · have hl : s.equiv (FreeGroup.of s.left) = FreeGroup.of s.right := by
      simp only [PeripheralHurwitzLetter.equiv, hn, Bool.false_eq_true, ite_false]
      change peripheralHurwitzHom s.left s.right (FreeGroup.of s.left) = _
      simp only [peripheralHurwitzHom, FreeGroup.lift_apply_of, ite_true]
    have hr : s.equiv (FreeGroup.of s.right) =
        FreeGroup.of s.right * FreeGroup.of s.left * (FreeGroup.of s.right)⁻¹ := by
      simp only [PeripheralHurwitzLetter.equiv, hn, Bool.false_eq_true, ite_false]
      change peripheralHurwitzHom s.left s.right (FreeGroup.of s.right) = _
      simp only [peripheralHurwitzHom, FreeGroup.lift_apply_of, hab.symm, ite_false, ite_true]
    rw [hl, hr, map_mul, map_mul, map_inv] at hp
    simp only [hn, Bool.false_eq_true, ite_false]
    omega
  · have hl : s.equiv (FreeGroup.of s.left) =
        (FreeGroup.of s.left)⁻¹ * FreeGroup.of s.right * FreeGroup.of s.left := by
      simp only [PeripheralHurwitzLetter.equiv, hn, ite_true]
      change peripheralHurwitzInvHom s.left s.right (FreeGroup.of s.left) = _
      simp only [peripheralHurwitzInvHom, FreeGroup.lift_apply_of, ite_true]
    have hr : s.equiv (FreeGroup.of s.right) = FreeGroup.of s.left := by
      simp only [PeripheralHurwitzLetter.equiv, hn, ite_true]
      change peripheralHurwitzInvHom s.left s.right (FreeGroup.of s.right) = _
      simp only [peripheralHurwitzInvHom, FreeGroup.lift_apply_of, hab.symm, ite_false, ite_true]
    rw [hl, hr, map_mul, map_mul, map_inv] at hp
    simp only [hn, ite_true]
    omega

end HodgeLean.Foundations.Program.G34Native
