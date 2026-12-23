module

public import HodgeLean.Foundations.Program.G34Native.PeripheralHurwitzPairLength
public import HodgeLean.Foundations.Program.G34Native.PeripheralConjugatorShortening

@[expose] public section

/-! # Passing from cancellation of a shortest conjugator to Artin length descent -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- A strict shortening of the affected retained conjugator gives the signed
adjacent descent of total image length.
Source: Artin, Theory of Braids, Annals of Mathematics 48 (1947), pp. 114–115. -/
theorem peripheral_hurwitz_conjugator_descent {n : ℕ}
    (β : FreeGroup (Fin n) ≃* FreeGroup (Fin n)) (σ : Equiv.Perm (Fin n))
    (c : Fin n → FreeGroup (Fin n))
    (hc : ∀ j, c j * FreeGroup.of (σ j) * (c j)⁻¹ = β (FreeGroup.of j))
    (hlast : ∀ j b, (c j).toWord.getLast? ≠ some (σ j, b))
    (hs : ∃ s : PeripheralHurwitzLetter n,
      if s.negative then
        FreeGroup.norm ((β (FreeGroup.of s.left))⁻¹ * c s.right) < FreeGroup.norm (c s.right)
      else
        FreeGroup.norm (β (FreeGroup.of s.right) * c s.left) < FreeGroup.norm (c s.left)) :
    ∃ s : PeripheralHurwitzLetter n,
      peripheralHurwitzLength (s.equiv.trans β).toMonoidHom <
        peripheralHurwitzLength β.toMonoidHom := by
  obtain ⟨s, hs⟩ := hs
  refine ⟨s, (peripheral_hurwitz_pair_shortening β s).mpr ?_⟩
  cases hn : s.negative
  · simp only [hn, Bool.false_eq_true, ite_false] at hs ⊢
    have h := peripheral_conjugator_shortening (σ s.left) (c s.left)
      (β (FreeGroup.of s.right)) (hlast s.left) hs
    rwa [hc s.left] at h
  · simp only [hn, ite_true] at hs ⊢
    have h := peripheral_conjugator_shortening (σ s.right) (c s.right)
      (β (FreeGroup.of s.left))⁻¹ (hlast s.right) hs
    rwa [hc s.right, inv_inv] at h

end HodgeLean.Foundations.Program.G34Native
