module

public import HodgeLean.Foundations.Program.G34Native.PeripheralHurwitzWords
public import HodgeLean.Foundations.Program.G34Native.PeripheralTripleHurwitz
public import HodgeLean.Foundations.Program.G34Native.PeripheralTripleBoundary
public import HodgeLean.Foundations.Program.G34Native.PeripheralHurwitzSquare

@[expose] public section

/-! # The three-strand full twist as a retained interval action -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The cube of the adjacent cycle is the positive three-puncture interval action.
Source: Farb–Margalit, A Primer on Mapping Class Groups, §9.3, full twists. -/
theorem peripheral_hurwitz_triple_interval {n : ℕ} (a b c : Fin n)
    (hab : b.val = a.val + 1) (hbc : c.val = b.val + 1)
    (s : PeripheralIntervalAction (peripheralFreeSphereTuple n))
    (hl : s.left = a.castSucc) (hr : s.right = c.castSucc) (hn : s.negative = false) :
    let H := (peripheralHurwitzHom a b).comp (peripheralHurwitzHom b c)
    H.comp (H.comp H) = s.hom := by
  have hneab : a ≠ b := by intro h; have := congrArg Fin.val h; omega
  have hneac : a ≠ c := by intro h; have := congrArg Fin.val h; omega
  have hnebc : b ≠ c := by intro h; have := congrArg Fin.val h; omega
  have hB : peripheralIntervalProduct (peripheralFreeSphereTuple n) a.castSucc c.castSucc =
      FreeGroup.of c * FreeGroup.of b * FreeGroup.of a := by
    rw [peripheral_triple_interval_product _ a.castSucc b.castSucc c.castSucc hab hbc]
    simp only [peripheralFreeSphereTuple, Fin.lastCases_castSucc]
  apply FreeGroup.ext_hom
  intro k
  have hmem : (a ≤ k ∧ k ≤ c) ↔ k = a ∨ k = b ∨ k = c := by
    constructor
    · intro hk
      by_cases hka : k = a
      · exact Or.inl hka
      · by_cases hkb : k = b
        · exact Or.inr (Or.inl hkb)
        · right; right
          apply Fin.ext
          have hka' : k.val ≠ a.val := fun h => hka (Fin.ext h)
          have hkb' : k.val ≠ b.val := fun h => hkb (Fin.ext h)
          have h₁ : a.val ≤ k.val := hk.1
          have h₂ : k.val ≤ c.val := hk.2
          omega
    · rintro (rfl | rfl | rfl)
      all_goals constructor <;> change _ ≤ _ <;> omega
  have hs := s.on_generator k.castSucc
  simp only [hl, hr, hn, Bool.false_eq_true, ite_false, hB,
    peripheralFreeSphereTuple, Fin.lastCases_castSucc, Fin.castSucc_le_castSucc_iff] at hs
  change ((peripheralHurwitzHom a b).comp (peripheralHurwitzHom b c))
    (((peripheralHurwitzHom a b).comp (peripheralHurwitzHom b c))
      (((peripheralHurwitzHom a b).comp (peripheralHurwitzHom b c)) (FreeGroup.of k))) = _
  rw [peripheral_hurwitz_triple_cube_generators a b c hneab hneac hnebc]
  simpa only [hmem] using hs.symm

/-- The positive six-letter full twist converts to one interval at any free rank. -/
theorem peripheral_three_hurwitz_intervals {n : ℕ} (s t : PeripheralHurwitzLetter n)
    (htl : t.left = s.right) (hs : s.negative = false) (ht : t.negative = false) :
    ∃ v : List (PeripheralIntervalAction (peripheralFreeSphereTuple n)),
      (∀ q ∈ v, q.right < Fin.last n) ∧
      ∀ x, peripheralHurwitzWord [s, t, s, t, s, t] x = peripheralActionWord v x := by
  have hbc : t.right.val = s.right.val + 1 := by rw [← htl]; exact t.adjacent
  have hac : s.left ≤ t.right := by
    change s.left.val ≤ t.right.val
    have ha := s.adjacent
    omega
  obtain ⟨q, hql, hqr, hqn⟩ := peripheral_interval_action_exists (peripheralFreeSphereTuple n)
    (peripheral_free_sphere_relation n) (peripheral_free_sphere_universal n)
    s.left.castSucc t.right.castSucc (Fin.castSucc_le_castSucc_iff.mpr hac) false
  refine ⟨[q], ?_, ?_⟩
  · intro u hu
    have hu' := List.mem_singleton.mp hu
    subst u
    rw [hqr]
    exact Fin.castSucc_lt_last _
  · intro x
    change s.equiv (t.equiv (s.equiv (t.equiv (s.equiv (t.equiv x))))) = q.hom x
    simp only [PeripheralHurwitzLetter.equiv, hs, ht, Bool.false_eq_true, ite_false, htl]
    exact DFunLike.congr_fun
      (peripheral_hurwitz_triple_interval s.left s.right t.right s.adjacent hbc q hql hqr hqn) x

end HodgeLean.Foundations.Program.G34Native
