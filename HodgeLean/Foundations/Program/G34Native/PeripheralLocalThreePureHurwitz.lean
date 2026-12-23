module

public import HodgeLean.Foundations.Program.G34Native.PeripheralLocalThreeCode
public import HodgeLean.Foundations.Program.G34Native.PeripheralThreeWordReduction
public import HodgeLean.Foundations.Program.G34Native.PeripheralIntervalClosureWords
public import HodgeLean.Foundations.Program.G34Native.PeripheralTripleHurwitzInterval

@[expose] public section

/-! # Pure words in a retained three-index block at arbitrary free rank -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- A pure word using the two adjacent pairs of one retained three-index block
converts to intervals at the same indices, with every other generator retained.
Source: Farb–Margalit, A Primer on Mapping Class Groups, §9.3, pure braid generators. -/
theorem peripheral_local_three_pure_hurwitz_intervals {n : ℕ} (a b c : Fin n)
    (hab : b.val = a.val + 1) (hbc : c.val = b.val + 1)
    (w : List (PeripheralHurwitzLetter n))
    (hw : ∀ s ∈ w, (s.left = a ∧ s.right = b) ∨ (s.left = b ∧ s.right = c))
    (hp : peripheralHurwitzPermutation w = Equiv.refl _) :
    ∃ v : List (PeripheralIntervalAction (peripheralFreeSphereTuple n)),
      (∀ s ∈ v, s.right < Fin.last n) ∧
      ∀ x, peripheralHurwitzWord w x = peripheralActionWord v x := by
  have hneab : a ≠ b := by intro h; have := congrArg Fin.val h; omega
  have hneac : a ≠ c := by intro h; have := congrArg Fin.val h; omega
  have hnebc : b ≠ c := by intro h; have := congrArg Fin.val h; omega
  let A : MulAut (FreeGroup (Fin n)) := peripheralHurwitzEquiv a b hneab
  let B : MulAut (FreeGroup (Fin n)) := peripheralHurwitzEquiv b c hnebc
  have hrel : A * B * A = B * A * B := by
    apply MulEquiv.ext
    intro x
    exact DFunLike.congr_fun
      (peripheral_hurwitz_braid_relation a b c hneab hneac hnebc) x
  have hstate : peripheralThreeWordState (w.map (peripheralLocalThreeLetterCode b)) =
      PeripheralThreeState.identity := by
    apply peripheral_local_three_state_identity a b c hneab hneac hnebc
    rw [peripheral_local_three_word_permutation a b c hneab hneac hnebc w hw, hp]
    rfl
  have hpcode : (peripheralThreeWordState (w.map (peripheralLocalThreeLetterCode b))).permutation = 1 := by
    rw [hstate]
    rfl
  have hmem := peripheral_three_pure_word_closure A B hrel (w.map (peripheralLocalThreeLetterCode b)) hpcode
  obtain ⟨p, hpl, hpr, hpn⟩ := peripheral_interval_action_exists (peripheralFreeSphereTuple n)
    (peripheral_free_sphere_relation n) (peripheral_free_sphere_universal n)
    a.castSucc b.castSucc (by change a.val ≤ b.val; omega) false
  obtain ⟨q, hql, hqr, hqn⟩ := peripheral_interval_action_exists (peripheralFreeSphereTuple n)
    (peripheral_free_sphere_relation n) (peripheral_free_sphere_universal n)
    b.castSucc c.castSucc (by change b.val ≤ c.val; omega) false
  obtain ⟨r, hrl, hrr, hrn⟩ := peripheral_interval_action_exists (peripheralFreeSphereTuple n)
    (peripheral_free_sphere_relation n) (peripheral_free_sphere_universal n)
    a.castSucc c.castSucc (by change a.val ≤ c.val; omega) false
  have hA : (A * A).toMonoidHom = p.hom :=
    peripheral_hurwitz_square_interval a b hab p hpl hpr hpn
  have hB : (B * B).toMonoidHom = q.hom :=
    peripheral_hurwitz_square_interval b c hbc q hql hqr hqn
  have hZ : (A * B * A * B * A * B).toMonoidHom = r.hom :=
    peripheral_hurwitz_triple_interval a b c hab hbc r hrl hrr hrn
  have hS : ∀ e ∈ ({A * A, B * B, A * B * A * B * A * B} : Set (MulAut (FreeGroup (Fin n)))),
      ∃ s : PeripheralIntervalAction (peripheralFreeSphereTuple n),
        s.right < Fin.last n ∧ e.toMonoidHom = s.hom := by
    intro e he
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨p, by rw [hpr]; exact Fin.castSucc_lt_last _, hA⟩
    · exact ⟨q, by rw [hqr]; exact Fin.castSucc_lt_last _, hB⟩
    · exact ⟨r, by rw [hrr]; exact Fin.castSucc_lt_last _, hZ⟩
  obtain ⟨v, hv, heq⟩ := peripheral_interval_closure_words (peripheralFreeSphereTuple n)
    (peripheral_free_sphere_relation n) (peripheral_free_sphere_universal n)
    (Fin.last n) _ hS _ hmem
  refine ⟨v, hv, ?_⟩
  intro x
  rw [← peripheral_local_three_word_value a b c hneab hnebc w hw x]
  exact heq x

end HodgeLean.Foundations.Program.G34Native
