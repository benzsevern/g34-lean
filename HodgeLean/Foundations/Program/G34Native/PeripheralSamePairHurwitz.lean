module

public import HodgeLean.Foundations.Program.G34Native.PeripheralHurwitzSquare
public import HodgeLean.Foundations.Program.G34Native.PeripheralHurwitzPermutation
public import HodgeLean.Foundations.Program.G34Native.PeripheralIntervalWordAppend

@[expose] public section

/-! # Signed Hurwitz pairs retaining arbitrary adjacent indices -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Two signed letters with the same adjacent indices give a signed interval word.
Source: Farb–Margalit, A Primer on Mapping Class Groups, §9.3. -/
theorem peripheral_same_pair_hurwitz {n : ℕ} (s t : PeripheralHurwitzLetter n)
    (htl : t.left = s.left) (htr : t.right = s.right) :
    ∃ v : List (PeripheralIntervalAction (peripheralFreeSphereTuple n)),
      (∀ q ∈ v, q.right < Fin.last n) ∧
      ∀ x, peripheralHurwitzWord [s, t] x = peripheralActionWord v x := by
  have hne : s.left ≠ s.right := by
    intro h
    have hv := congrArg Fin.val h
    have ha := s.adjacent
    omega
  let e := peripheralHurwitzEquiv s.left s.right hne
  have hse : s.equiv = if s.negative then e.symm else e := by
    simp only [PeripheralHurwitzLetter.equiv] <;> rfl
  have hte : t.equiv = if t.negative then e.symm else e := by
    simp only [PeripheralHurwitzLetter.equiv, htl, htr] <;> rfl
  obtain ⟨q, hql, hqr, hqn⟩ := peripheral_interval_action_exists (peripheralFreeSphereTuple n)
    (peripheral_free_sphere_relation n) (peripheral_free_sphere_universal n)
    s.left.castSucc s.right.castSucc (by
      change s.left.val ≤ s.right.val
      have ha := s.adjacent
      omega) s.negative
  have hq : q.right < Fin.last n := by rw [hqr]; exact Fin.castSucc_lt_last _
  cases hs : s.negative <;> cases ht : t.negative
  · refine ⟨[q], ?_, ?_⟩
    · intro u hu
      have hu' := List.mem_singleton.mp hu
      subst u
      exact hq
    · intro x
      change s.equiv (t.equiv x) = q.hom x
      simp only [hse, hte, hs, ht, Bool.false_eq_true, ite_false, ite_true]
      exact DFunLike.congr_fun
        (peripheral_hurwitz_square_interval s.left s.right s.adjacent q hql hqr (hqn.trans hs)) x
  · refine ⟨[], by simp, ?_⟩
    intro x
    change s.equiv (t.equiv x) = x
    simp only [hse, hte, hs, ht, Bool.false_eq_true, ite_false, ite_true]
    exact e.apply_symm_apply x
  · refine ⟨[], by simp, ?_⟩
    intro x
    change s.equiv (t.equiv x) = x
    simp only [hse, hte, hs, ht, Bool.false_eq_true, ite_false, ite_true]
    exact e.symm_apply_apply x
  · refine ⟨[q], ?_, ?_⟩
    · intro u hu
      have hu' := List.mem_singleton.mp hu
      subst u
      exact hq
    · intro x
      change s.equiv (t.equiv x) = q.hom x
      simp only [hse, hte, hs, ht, Bool.false_eq_true, ite_false, ite_true]
      exact DFunLike.congr_fun
        (peripheral_hurwitz_inverse_square_interval s.left s.right s.adjacent q hql hqr (hqn.trans hs)) x

/-- Consecutive letters retaining the same pair cancel their permutations. -/
theorem peripheral_same_pair_hurwitz_permutation {n : ℕ}
    (s t : PeripheralHurwitzLetter n) (htl : t.left = s.left) (htr : t.right = s.right)
    (w : List (PeripheralHurwitzLetter n)) :
    peripheralHurwitzPermutation (s :: t :: w) = peripheralHurwitzPermutation w := by
  simp only [peripheralHurwitzPermutation, htl, htr]
  apply Equiv.ext
  intro j
  exact Equiv.swap_apply_self s.left s.right (peripheralHurwitzPermutation w j)

/-- A pure word using one retained adjacent pair is an interval word at any rank. -/
theorem peripheral_same_pair_hurwitz_intervals {n : ℕ} (p : PeripheralHurwitzLetter n)
    (w : List (PeripheralHurwitzLetter n))
    (hw : ∀ t ∈ w, t.left = p.left ∧ t.right = p.right)
    (hp : peripheralHurwitzPermutation w = Equiv.refl _) :
    ∃ v : List (PeripheralIntervalAction (peripheralFreeSphereTuple n)),
      (∀ q ∈ v, q.right < Fin.last n) ∧
      ∀ x, peripheralHurwitzWord w x = peripheralActionWord v x := by
  revert hw hp
  induction w using List.twoStepInduction with
  | nil =>
      intro _ _
      exact ⟨[], by simp, fun _ => rfl⟩
  | singleton s =>
      intro hw hp
      obtain ⟨hsl, hsr⟩ := hw s (by simp)
      have hz := congrArg (fun q : Equiv.Perm (Fin n) => q p.left) hp
      simp only [peripheralHurwitzPermutation, hsl, hsr, Equiv.trans_apply,
        Equiv.refl_apply, Equiv.swap_apply_left] at hz
      have hv := congrArg Fin.val hz
      have ha := p.adjacent
      omega
  | cons_cons s t w ih _ =>
      intro hw hp
      obtain ⟨hsl, hsr⟩ := hw s (by simp)
      obtain ⟨htl, htr⟩ := hw t (by simp)
      have hl : t.left = s.left := htl.trans hsl.symm
      have hr : t.right = s.right := htr.trans hsr.symm
      have hpw : peripheralHurwitzPermutation w = Equiv.refl _ := by
        rwa [peripheral_same_pair_hurwitz_permutation s t hl hr] at hp
      obtain ⟨u, hu, hpair⟩ := peripheral_same_pair_hurwitz s t hl hr
      obtain ⟨v, hv, hrest⟩ := ih (fun q hq => hw q (by simp [hq])) hpw
      refine ⟨u ++ v, ?_, ?_⟩
      · intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · exact hu q hq
        · exact hv q hq
      · intro x
        rw [peripheral_action_word_append]
        change peripheralHurwitzWord [s, t] (peripheralHurwitzWord w x) =
          peripheralActionWord u (peripheralActionWord v x)
        rw [hpair, hrest]

end HodgeLean.Foundations.Program.G34Native
