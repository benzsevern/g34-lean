module

public import HodgeLean.Foundations.Program.G34Native.PeripheralHurwitzDescent

@[expose] public section

/-! # Well-founded assembly of Artin generation from adjacent length descent -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Strict adjacent length descent generates the entire boundary-preserving
Hurwitz action; intermediate peripheral labels may be permuted.
Source: Artin, Theory of Braids, Annals of Mathematics 48 (1947), pp. 114–115,
induction in the proof of Theorem 16. -/
theorem peripheral_hurwitz_generation {n : ℕ} (hn : 2 ≤ n)
    (β : FreeGroup (Fin n) ≃* FreeGroup (Fin n)) (σ : Equiv.Perm (Fin n))
    (hc : ∀ j, IsConj (FreeGroup.of (σ j)) (β (FreeGroup.of j)))
    (hfix : β (List.ofFn (FreeGroup.of : Fin n → _)).reverse.prod =
      (List.ofFn (FreeGroup.of : Fin n → _)).reverse.prod) :
    ∃ w : List (PeripheralHurwitzLetter n), ∀ x, β x = peripheralHurwitzWord w x := by
  classical
  generalize hlen : peripheralHurwitzLength β.toMonoidHom = m
  induction m using Nat.strong_induction_on generalizing β σ with
  | ind m ih =>
      by_cases hid : β = MulEquiv.refl _
      · subst β
        exact ⟨[], fun _ => rfl⟩
      obtain ⟨s, hs⟩ := peripheral_hurwitz_length_descent_aux hn β σ hc hfix hid
      let γ := s.equiv.trans β
      let τ := (Equiv.swap s.left s.right).trans σ
      have hcγ : ∀ j, IsConj (FreeGroup.of (τ j)) (γ (FreeGroup.of j)) := by
        intro j
        exact (hc (Equiv.swap s.left s.right j)).trans
          (β.toMonoidHom.map_isConj (s.conjugacy j))
      have hbγ : γ (List.ofFn (FreeGroup.of : Fin n → _)).reverse.prod =
          (List.ofFn (FreeGroup.of : Fin n → _)).reverse.prod := by
        change β (s.equiv _) = _
        rw [s.boundary, hfix]
      have hshort : peripheralHurwitzLength γ.toMonoidHom < m := by
        rw [← hlen]
        exact hs
      obtain ⟨w, hw⟩ := ih _ hshort γ τ hcγ hbγ rfl
      refine ⟨w ++ [s.reverse], ?_⟩
      intro x
      rw [peripheral_hurwitz_word_append]
      change β x = peripheralHurwitzWord w (s.reverse.equiv x)
      rw [← hw, s.reverse_equiv]
      change β x = β (s.equiv (s.equiv.symm x))
      rw [s.equiv.apply_symm_apply]

end HodgeLean.Foundations.Program.G34Native
