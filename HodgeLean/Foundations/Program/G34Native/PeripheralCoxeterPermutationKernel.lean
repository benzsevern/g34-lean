module

public import HodgeLean.Foundations.Program.G34Native.PeripheralCoxeterInsertion

@[expose] public section

/-! # The permutation kernel for finite adjacent involutions -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The descending tail sends its retained lower endpoint to the last index. -/
theorem peripheral_coxeter_tail_permutation {G : Type*} [Group G] (s : ℕ → G)
    (p : G →* Equiv.Perm ℕ) (N : ℕ)
    (hp : ∀ i, i < N → p (s i) = Equiv.swap i (i + 1))
    {m k : ℕ} (hm : m ≤ N) (hk : k ≤ m) :
    p (peripheralCoxeterTail s m k) k = m := by
  induction m with
  | zero =>
      have : k = 0 := by omega
      subst k
      simp [peripheralCoxeterTail]
  | succ m ih =>
      by_cases heq : k = m + 1
      · subst k
        rw [peripheral_coxeter_tail_empty s (le_refl _)]
        simp
      · have hkm : k ≤ m := by omega
        rw [peripheralCoxeterTail, if_pos hkm, map_mul, Equiv.Perm.mul_apply,
          ih (by omega) hkm, hp m (by omega), Equiv.swap_apply_left]

/-- A word omitting the last adjacent generator fixes that last index literally. -/
theorem peripheral_coxeter_lower_word_fixes {G : Type*} [Group G] (s : ℕ → G)
    (p : G →* Equiv.Perm ℕ) (m : ℕ)
    (hp : ∀ i, i < m → p (s i) = Equiv.swap i (i + 1))
    (u : List ℕ) (hu : ∀ i ∈ u, i + 1 < m) :
    p ((u.map s).prod) m = m := by
  induction u with
  | nil => simp
  | cons i u ih =>
      have hi := hu i (by simp)
      have ht := ih (fun j hj => hu j (by simp [hj]))
      simp only [List.map_cons, List.prod_cons, map_mul, Equiv.Perm.mul_apply]
      rw [ht, hp i (by omega)]
      exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)

/-- Adjacent involutions satisfying the braid and distant commutation relations
have trivial kernel under their literal adjacent-swap permutation map. -/
theorem peripheral_coxeter_permutation_kernel {G : Type*} [Group G] (s : ℕ → G)
    (p : G →* Equiv.Perm ℕ) (m : ℕ)
    (hs : ∀ i, i < m → s i * s i = 1)
    (hb : ∀ j, j + 1 < m → s (j + 1) * s j * s (j + 1) = s j * s (j + 1) * s j)
    (hc : ∀ j l, j < m → l < m → j + 1 < l → Commute (s j) (s l))
    (hp : ∀ i, i < m → p (s i) = Equiv.swap i (i + 1))
    (w : List ℕ) (hw : ∀ i ∈ w, i < m) (hwp : p ((w.map s).prod) = 1) :
    (w.map s).prod = 1 := by
  induction m generalizing w with
  | zero =>
      have hw0 : w = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro i hi
        have := hw i hi
        omega
      rw [hw0]
      rfl
  | succ m ih =>
      obtain ⟨u, k, hk, hu, he⟩ := peripheral_coxeter_insertion s (m + 1) hs hb hc w hw
      have htail := peripheral_coxeter_tail_permutation s p (m + 1) hp (le_refl _) hk
      have hfix := peripheral_coxeter_lower_word_fixes s p (m + 1) hp u hu
      have hval := congrArg (fun q : Equiv.Perm ℕ => q k) hwp
      rw [he, map_mul, Equiv.Perm.mul_apply, htail, hfix] at hval
      change m + 1 = k at hval
      rw [← hval, peripheral_coxeter_tail_empty s (le_refl _), mul_one] at he
      rw [he]
      exact ih (fun i hi => hs i (by omega))
        (fun j hj => hb j (by omega))
        (fun j l hj hl hjl => hc j l (by omega) (by omega) hjl)
        (fun i hi => hp i (by omega)) u (fun i hi => by have := hu i hi; omega)
        (by rw [← he]; exact hwp)

end HodgeLean.Foundations.Program.G34Native
