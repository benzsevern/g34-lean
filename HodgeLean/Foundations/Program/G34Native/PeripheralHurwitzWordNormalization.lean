module

public import HodgeLean.Foundations.Program.G34Native.PeripheralHurwitzInverseNormalization
public import HodgeLean.Foundations.Program.G34Native.PeripheralHurwitzWordEquiv

@[expose] public section

/-! # Signed Hurwitz words normalize finite signed interval words -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Either sign of a retained adjacent letter normalizes either interval sign. -/
theorem peripheral_hurwitz_letter_normalization {n : ℕ} (e : PeripheralHurwitzLetter n)
    (s : PeripheralIntervalAction (peripheralFreeSphereTuple n))
    (hfinite : s.right < Fin.last n) :
    ∃ v : List (PeripheralIntervalAction (peripheralFreeSphereTuple n)),
      (∀ t ∈ v, t.right < Fin.last n) ∧
      ∀ x, e.equiv (s.hom (e.equiv.symm x)) = peripheralActionWord v x := by
  cases hn : e.negative
  · obtain ⟨v, hv, heq⟩ := peripheral_hurwitz_signed_interval_normalization
      e.left e.right e.adjacent s hfinite
    refine ⟨v, hv, ?_⟩
    intro x
    simp only [PeripheralHurwitzLetter.equiv, hn, Bool.false_eq_true, ite_false]
    change peripheralHurwitzHom e.left e.right
      (s.hom (peripheralHurwitzInvHom e.left e.right x)) = _
    exact heq x
  · obtain ⟨v, hv, heq⟩ := peripheral_hurwitz_inverse_normalization
      e.left e.right e.adjacent s hfinite
    refine ⟨v, hv, ?_⟩
    intro x
    simp only [PeripheralHurwitzLetter.equiv, hn, ite_true]
    change peripheralHurwitzInvHom e.left e.right
      (s.hom (peripheralHurwitzHom e.left e.right x)) = _
    exact heq x

/-- A retained signed letter normalizes every finite signed interval word. -/
theorem peripheral_hurwitz_letter_word_normalization {n : ℕ} (e : PeripheralHurwitzLetter n)
    (u : List (PeripheralIntervalAction (peripheralFreeSphereTuple n)))
    (hu : ∀ s ∈ u, s.right < Fin.last n) :
    ∃ v : List (PeripheralIntervalAction (peripheralFreeSphereTuple n)),
      (∀ t ∈ v, t.right < Fin.last n) ∧
      ∀ x, e.equiv (peripheralActionWord u (e.equiv.symm x)) = peripheralActionWord v x := by
  revert hu
  induction u with
  | nil =>
      intro _
      refine ⟨[], by simp, ?_⟩
      intro x
      exact e.equiv.apply_symm_apply x
  | cons s u ih =>
      intro hu
      obtain ⟨v, hv, hs⟩ := peripheral_hurwitz_letter_normalization e s (hu s (by simp))
      obtain ⟨z, hz, ht⟩ := ih (fun s hs => hu s (by simp [hs]))
      refine ⟨v ++ z, ?_, ?_⟩
      · intro s hs
        rcases List.mem_append.mp hs with hs | hs
        · exact hv s hs
        · exact hz s hs
      · intro x
        rw [peripheral_action_word_append]
        have h := hs (e.equiv (peripheralActionWord u (e.equiv.symm x)))
        rw [e.equiv.symm_apply_apply, ht] at h
        exact h

/-- Every retained signed Hurwitz word normalizes a finite signed interval action,
with the entire action and every endpoint bound retained. -/
theorem peripheral_hurwitz_word_interval_normalization {n : ℕ}
    (w : List (PeripheralHurwitzLetter n))
    (s : PeripheralIntervalAction (peripheralFreeSphereTuple n))
    (hfinite : s.right < Fin.last n) :
    ∃ v : List (PeripheralIntervalAction (peripheralFreeSphereTuple n)),
      (∀ t ∈ v, t.right < Fin.last n) ∧
      ∀ x, peripheralHurwitzWordEquiv w
        (s.hom ((peripheralHurwitzWordEquiv w).symm x)) = peripheralActionWord v x := by
  induction w with
  | nil => exact ⟨[s], by simpa using hfinite, fun _ => rfl⟩
  | cons e w ih =>
      obtain ⟨v, hv, hw⟩ := ih
      obtain ⟨z, hz, he⟩ := peripheral_hurwitz_letter_word_normalization e v hv
      refine ⟨z, hz, ?_⟩
      intro x
      rw [peripheral_hurwitz_word_equiv_cons]
      change e.equiv ((peripheralHurwitzWordEquiv w)
        (s.hom ((peripheralHurwitzWordEquiv w).symm (e.equiv.symm x)))) = _
      rw [hw]
      exact he x

end HodgeLean.Foundations.Program.G34Native
