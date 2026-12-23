module

public import HodgeLean.Foundations.Program.G34Native.PeripheralHurwitzWordNormalization

@[expose] public section

/-! # Converting conjugates of adjacent squares to finite interval words -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Either signed adjacent square is one retained finite interval action. -/
theorem peripheral_hurwitz_square_action {n : ℕ} (e : PeripheralHurwitzLetter n) :
    ∃ s : PeripheralIntervalAction (peripheralFreeSphereTuple n),
      s.right < Fin.last n ∧ e.equiv.toMonoidHom.comp e.equiv.toMonoidHom = s.hom := by
  obtain ⟨s, hsl, hsr, hsn⟩ := peripheral_interval_action_exists (peripheralFreeSphereTuple n)
    (peripheral_free_sphere_relation n) (peripheral_free_sphere_universal n)
    e.left.castSucc e.right.castSucc (by change e.left.val ≤ e.right.val; have := e.adjacent; omega)
    e.negative
  refine ⟨s, by rw [hsr]; exact Fin.castSucc_lt_last _, ?_⟩
  cases hn : e.negative
  · simp only [PeripheralHurwitzLetter.equiv, hn, Bool.false_eq_true, ite_false]
    change (peripheralHurwitzHom e.left e.right).comp (peripheralHurwitzHom e.left e.right) = _
    exact peripheral_hurwitz_square_interval e.left e.right e.adjacent s hsl hsr (hsn.trans hn)
  · simp only [PeripheralHurwitzLetter.equiv, hn, ite_true]
    change (peripheralHurwitzInvHom e.left e.right).comp (peripheralHurwitzInvHom e.left e.right) = _
    exact peripheral_hurwitz_inverse_square_interval e.left e.right e.adjacent s hsl hsr (hsn.trans hn)

/-- Conjugating a signed adjacent square by an arbitrary signed Hurwitz word
retains a finite interval word at all original endpoints. -/
theorem peripheral_hurwitz_conjugated_square_word {n : ℕ}
    (u : List (PeripheralHurwitzLetter n)) (e : PeripheralHurwitzLetter n) :
    ∃ v : List (PeripheralIntervalAction (peripheralFreeSphereTuple n)),
      (∀ t ∈ v, t.right < Fin.last n) ∧
      ∀ x, (peripheralHurwitzWordEquiv u * e.equiv * e.equiv *
        (peripheralHurwitzWordEquiv u)⁻¹) x = peripheralActionWord v x := by
  obtain ⟨s, hs, he⟩ := peripheral_hurwitz_square_action e
  obtain ⟨v, hv, hu⟩ := peripheral_hurwitz_word_interval_normalization u s hs
  refine ⟨v, hv, ?_⟩
  intro x
  change peripheralHurwitzWordEquiv u
    ((e.equiv.toMonoidHom.comp e.equiv.toMonoidHom) ((peripheralHurwitzWordEquiv u).symm x)) = _
  rw [he]
  exact hu x

/-- A finite product of retained conjugated squares converts to a finite interval
word, with the entire automorphism and all endpoint bounds retained. -/
theorem peripheral_hurwitz_square_factor_words {n : ℕ}
    (f : List (List (PeripheralHurwitzLetter n) × PeripheralHurwitzLetter n)) :
    ∃ v : List (PeripheralIntervalAction (peripheralFreeSphereTuple n)),
      (∀ t ∈ v, t.right < Fin.last n) ∧
      ∀ x, ((f.map (fun (p : List (PeripheralHurwitzLetter n) × PeripheralHurwitzLetter n) => peripheralHurwitzWordEquiv p.1 * p.2.equiv * p.2.equiv *
        (peripheralHurwitzWordEquiv p.1)⁻¹)).prod) x = peripheralActionWord v x := by
  induction f with
  | nil => exact ⟨[], by simp, fun _ => rfl⟩
  | cons p f ih =>
      obtain ⟨v, hv, hp⟩ := peripheral_hurwitz_conjugated_square_word p.1 p.2
      obtain ⟨z, hz, hf⟩ := ih
      refine ⟨v ++ z, ?_, ?_⟩
      · intro t ht
        rcases List.mem_append.mp ht with ht | ht
        · exact hv t ht
        · exact hz t ht
      · intro x
        rw [peripheral_action_word_append]
        change (peripheralHurwitzWordEquiv p.1 * p.2.equiv * p.2.equiv *
          (peripheralHurwitzWordEquiv p.1)⁻¹)
          (((f.map (fun (p : List (PeripheralHurwitzLetter n) × PeripheralHurwitzLetter n) => peripheralHurwitzWordEquiv p.1 * p.2.equiv * p.2.equiv *
            (peripheralHurwitzWordEquiv p.1)⁻¹)).prod) x) =
          peripheralActionWord v (peripheralActionWord z x)
        rw [hp, hf]

end HodgeLean.Foundations.Program.G34Native
