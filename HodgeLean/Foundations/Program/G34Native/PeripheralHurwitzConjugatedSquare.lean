module

public import HodgeLean.Foundations.Program.G34Native.PeripheralBraidSquareFactorization
public import HodgeLean.Foundations.Program.G34Native.PeripheralTripleHurwitzInterval

@[expose] public section

/-! # Rewriting the first nonconsecutive pure Hurwitz generator -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The conjugated adjacent square is the product of the two inverse adjacent
squares and the intervening full twist, retaining composition order. -/
theorem peripheral_hurwitz_conjugated_square {n : ℕ} (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    let H := (peripheralHurwitzHom a b).comp (peripheralHurwitzHom b c)
    (peripheralHurwitzHom b c).comp
        ((peripheralHurwitzHom a b).comp
          ((peripheralHurwitzHom a b).comp (peripheralHurwitzInvHom b c))) =
      ((peripheralHurwitzInvHom a b).comp (peripheralHurwitzInvHom a b)).comp
        ((H.comp (H.comp H)).comp
          ((peripheralHurwitzInvHom b c).comp (peripheralHurwitzInvHom b c))) := by
  let A : MulAut (FreeGroup (Fin n)) := peripheralHurwitzEquiv a b hab
  let B : MulAut (FreeGroup (Fin n)) := peripheralHurwitzEquiv b c hbc
  have hrel : A * B * A = B * A * B := by
    apply MulEquiv.ext
    intro x
    exact DFunLike.congr_fun (peripheral_hurwitz_braid_relation a b c hab hac hbc) x
  have heq := peripheral_braid_square_factorization A B hrel
  apply MonoidHom.ext
  intro x
  exact DFunLike.congr_fun heq x

/-- A neighboring-conjugated square is a signed interval word at arbitrary rank. -/
theorem peripheral_conjugated_square_intervals {n : ℕ} (s t : PeripheralHurwitzLetter n)
    (hmid : t.left = s.right) (hs : s.negative = false) (ht : t.negative = false) :
    ∃ v : List (PeripheralIntervalAction (peripheralFreeSphereTuple n)),
      (∀ q ∈ v, q.right < Fin.last n) ∧
      ∀ x, peripheralHurwitzWord [t, s, s, t.reverse] x = peripheralActionWord v x := by
  have hab := s.adjacent
  have hbc : t.right.val = s.right.val + 1 := by rw [← hmid]; exact t.adjacent
  have hneab : s.left ≠ s.right := by intro h; have := congrArg Fin.val h; omega
  have hneac : s.left ≠ t.right := by intro h; have := congrArg Fin.val h; omega
  have hnebc : s.right ≠ t.right := by intro h; have := congrArg Fin.val h; omega
  have hleab : s.left.castSucc ≤ s.right.castSucc := by
    change s.left.val ≤ s.right.val
    omega
  have hleac : s.left.castSucc ≤ t.right.castSucc := by
    change s.left.val ≤ t.right.val
    omega
  have hlebc : s.right.castSucc ≤ t.right.castSucc := by
    change s.right.val ≤ t.right.val
    omega
  obtain ⟨p, hpl, hpr, hpn⟩ := peripheral_interval_action_exists (peripheralFreeSphereTuple n)
    (peripheral_free_sphere_relation n) (peripheral_free_sphere_universal n)
    s.left.castSucc s.right.castSucc hleab true
  obtain ⟨q, hql, hqr, hqn⟩ := peripheral_interval_action_exists (peripheralFreeSphereTuple n)
    (peripheral_free_sphere_relation n) (peripheral_free_sphere_universal n)
    s.left.castSucc t.right.castSucc hleac false
  obtain ⟨r, hrl, hrr, hrn⟩ := peripheral_interval_action_exists (peripheralFreeSphereTuple n)
    (peripheral_free_sphere_relation n) (peripheral_free_sphere_universal n)
    s.right.castSucc t.right.castSucc hlebc true
  have hp := peripheral_hurwitz_inverse_square_interval s.left s.right hab p hpl hpr hpn
  have hq := peripheral_hurwitz_triple_interval s.left s.right t.right hab hbc q hql hqr hqn
  have hr := peripheral_hurwitz_inverse_square_interval s.right t.right hbc r hrl hrr hrn
  have hraw := peripheral_hurwitz_conjugated_square s.left s.right t.right hneab hneac hnebc
  dsimp only at hraw
  rw [hp, hq, hr] at hraw
  refine ⟨[p, q, r], ?_, ?_⟩
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · rw [hpr]; exact Fin.castSucc_lt_last _
    · rw [hqr]; exact Fin.castSucc_lt_last _
    · rw [hrr]; exact Fin.castSucc_lt_last _
  · intro x
    change t.equiv (s.equiv (s.equiv (t.reverse.equiv x))) = p.hom (q.hom (r.hom x))
    rw [t.reverse_equiv]
    simp only [PeripheralHurwitzLetter.equiv, hs, ht, Bool.false_eq_true, ite_false, hmid]
    exact DFunLike.congr_fun hraw x

end HodgeLean.Foundations.Program.G34Native
