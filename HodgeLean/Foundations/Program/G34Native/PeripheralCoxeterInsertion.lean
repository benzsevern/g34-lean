module

public import HodgeLean.Foundations.Program.G34Native.PeripheralCoxeterTailSlide

@[expose] public section

/-! # Descending-tail insertion for finite adjacent-generator words -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Every finite adjacent-generator word factors into a word omitting the last
generator and one descending tail. All indices of the shorter word are retained. -/
theorem peripheral_coxeter_insertion {G : Type*} [Group G] (s : ℕ → G) (m : ℕ)
    (hs : ∀ i, i < m → s i * s i = 1)
    (hb : ∀ j, j + 1 < m → s (j + 1) * s j * s (j + 1) = s j * s (j + 1) * s j)
    (hc : ∀ j l, j < m → l < m → j + 1 < l → Commute (s j) (s l))
    (w : List ℕ) (hw : ∀ i ∈ w, i < m) :
    ∃ u : List ℕ, ∃ k : ℕ, k ≤ m ∧ (∀ i ∈ u, i + 1 < m) ∧
      (w.map s).prod = (u.map s).prod * peripheralCoxeterTail s m k := by
  induction w using List.reverseRecOn with
  | nil =>
      refine ⟨[], m, le_refl _, by simp, ?_⟩
      simp only [List.map_nil, List.prod_nil, one_mul]
      exact (peripheral_coxeter_tail_empty s (le_refl _)).symm
  | append_singleton w i ih =>
      have hi : i < m := hw i (by simp)
      obtain ⟨u, k, hk, hu, he⟩ := ih (fun j hj => hw j (by simp [hj]))
      have hprod : ((w ++ [i]).map s).prod =
          (u.map s).prod * (peripheralCoxeterTail s m k * s i) := by
        simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append,
          List.prod_cons, List.prod_nil, mul_one, he, mul_assoc]
      by_cases hleft : i + 1 < k
      · have ht := peripheral_coxeter_tail_commute s (m := m) (k := k) (i := i)
          (fun j hj hjm => hc i j hi hjm (by omega))
        refine ⟨u ++ [i], k, hk, ?_, ?_⟩
        · intro j hj
          rcases List.mem_append.mp hj with hj | hj
          · exact hu j hj
          · have hji : j = i := by simpa using hj
            subst j
            omega
        · rw [hprod, ht.eq.symm]
          simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append,
            List.prod_cons, List.prod_nil, mul_one, mul_assoc]
      · by_cases hext : i + 1 = k
        · refine ⟨u, i, by omega, hu, ?_⟩
          rw [hprod, ← hext, peripheral_coxeter_tail_extend s hi]
        · by_cases heq : i = k
          · refine ⟨u, k + 1, by omega, hu, ?_⟩
            rw [hprod, heq, peripheral_coxeter_tail_cancel s (by omega) (hs k (by omega))]
          · have hki : k < i := by omega
            refine ⟨u ++ [i - 1], k, hk, ?_, ?_⟩
            · intro j hj
              rcases List.mem_append.mp hj with hj | hj
              · exact hu j hj
              · have hji : j = i - 1 := by simpa using hj
                subst j
                omega
            · rw [hprod, peripheral_coxeter_tail_slide s m hb hc (le_refl _) hki hi]
              simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append,
                List.prod_cons, List.prod_nil, mul_one, mul_assoc]

end HodgeLean.Foundations.Program.G34Native
