module

public import HodgeLean.Foundations.Library.Hilbert.MacaulayColexStepsDefs
import HodgeLean.Foundations.Library.Hilbert.MacaulayUpperShadow
import HodgeLean.Foundations.Library.Hilbert.MacaulayColexBlocks

@[expose] public section

namespace HodgeLean.Foundations.Library.Hilbert

/-- A colex initial segment of the same size maximizes the successor count.
Source: Clements and Lindström, J. Combinatorial Theory 7 (1969), 230–238. -/
theorem exists_monomialColexInitial_card_successors_ge_aux {σ : Type*} [Fintype σ]
    (e : σ ≃ Fin (Fintype.card σ)) (d : ℕ) (B : Finset (σ →₀ ℕ))
    (hB : ∀ m ∈ B, m.degree = d) :
    ∃ B' : Finset (σ →₀ ℕ), B'.card = B.card ∧ (∀ m ∈ B', m.degree = d) ∧
      IsMonomialColexInitial e d B' ∧
      (monomialColexSuccessors d B).card ≤ (monomialColexSuccessors d B').card := by
  classical
  have hBsub : B ⊆ monomialDegreeSlice σ d := by
    intro m hm
    simpa only [monomialDegreeSlice, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hB m hm
  obtain ⟨I, hcard, hI, hinit⟩ :=
    exists_monomialColexInitial_card_eq e d B.card (Finset.card_le_card hBsub)
  have hIsub : I ⊆ monomialDegreeSlice σ d := by
    intro m hm
    simpa only [monomialDegreeSlice, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hI m hm
  have hcomplCard :
      (monomialDegreeSlice σ d \ I).card = (monomialDegreeSlice σ d \ B).card := by
    rw [Finset.card_sdiff_of_subset hIsub, Finset.card_sdiff_of_subset hBsub, hcard]
  have hterminal : IsMonomialColexInitial e d
      (monomialDegreeSlice σ d \ (monomialDegreeSlice σ d \ I)) := by
    rw [Finset.sdiff_sdiff_eq_self hIsub]
    exact hinit
  have hshadow := card_monomialUpperShadow_le_of_colex_compl e d
    (monomialDegreeSlice σ d \ B) (monomialDegreeSlice σ d \ I)
    Finset.sdiff_subset Finset.sdiff_subset hcomplCard hterminal
  have hcountB := card_monomialColexSuccessors_add_card_upperShadow d B
  have hcountI := card_monomialColexSuccessors_add_card_upperShadow d I
  exact ⟨I, hcard, hI, hinit, by omega⟩

#print axioms exists_monomialColexInitial_card_successors_ge_aux

/-- Partition successors of an initial segment by deletion of their least variable.
Source: Macaulay, Proc. London Math. Soc. (2) 26 (1927), 531–555. -/
theorem card_monomialColexSuccessors_eq_sum_aux {σ : Type*} [Fintype σ]
    (e : σ ≃ Fin (Fintype.card σ)) (d : ℕ) (B : Finset (σ →₀ ℕ))
    (hB : ∀ m ∈ B, m.degree = d) (hinit : IsMonomialColexInitial e d B) :
    (monomialColexSuccessors d B).card = ∑ m ∈ B, monomialColexExtensionWeight e m := by
  classical
  let choices (m : σ →₀ ℕ) := Finset.univ.filter fun i => ∀ j ∈ m.support, e i ≤ e j
  change (monomialColexSuccessors d B).card = ∑ m ∈ B, (choices m).card
  rw [← Finset.card_sigma]
  let insertVar (p : Σ _ : σ →₀ ℕ, σ) := p.1 + Finsupp.single p.2 1
  have positive (p : Σ _ : σ →₀ ℕ, σ) : 1 ≤ insertVar p p.2 := by
    simp only [insertVar, Finsupp.add_apply, Finsupp.single_eq_same]
    omega
  have least (p : Σ _ : σ →₀ ℕ, σ) (hp : p.2 ∈ choices p.1)
      (j : σ) (hj : 1 ≤ insertVar p j) : e p.2 ≤ e j := by
    by_cases h : j = p.2
    · rw [h]
    · apply (Finset.mem_filter.mp hp).2 j
      apply Finsupp.mem_support_iff.mpr
      simp only [insertVar, Finsupp.add_apply, Finsupp.single_eq_of_ne h, add_zero] at hj
      omega
  have recover (p : Σ _ : σ →₀ ℕ, σ) : insertVar p - Finsupp.single p.2 1 = p.1 :=
    add_tsub_cancel_right _ _
  symm
  apply Finset.card_bij (fun p _ => insertVar p)
  · intro p hp
    obtain ⟨hm, hi⟩ := Finset.mem_sigma.mp hp
    apply mem_monomialColexSuccessors.mpr
    have hdeg : (insertVar p).degree = d + 1 := by
      simp only [insertVar, map_add, Finsupp.degree_single, hB p.1 hm]
    refine ⟨hdeg, fun j hj => ?_⟩
    by_cases h : j = p.2
    · rw [h, recover]
      exact hm
    have hlt := lt_of_le_of_ne (least p hi j hj) (fun he => h (e.injective he).symm)
    have hle : Finsupp.single j 1 ≤ insertVar p := Finsupp.single_le_iff.mpr hj
    have hsubdeg := congrArg (fun m : σ →₀ ℕ => m.degree) (tsub_add_cancel_of_le hle)
    rw [map_add, Finsupp.degree_single, hdeg] at hsubdeg
    apply hinit p.1 hm _ (by omega)
    refine ⟨j, ?_, fun t ht => ?_⟩
    · simp only [insertVar, Finsupp.tsub_apply, Finsupp.add_apply,
        Finsupp.single_eq_of_ne h, Finsupp.single_eq_same, add_zero] at hj ⊢
      omega
    · have htj : t ≠ j := fun he => (lt_irrefl _ : ¬ e j < e j) (he ▸ ht)
      have hti : t ≠ p.2 := fun he => (lt_irrefl _ : ¬ e p.2 < e p.2)
        (hlt.trans (he ▸ ht))
      simp only [insertVar, Finsupp.tsub_apply, Finsupp.add_apply,
        Finsupp.single_eq_of_ne htj, Finsupp.single_eq_of_ne hti, add_zero, tsub_zero]
  · intro p hp q hq he
    have hpq := least p (Finset.mem_sigma.mp hp).2 q.2 (he.symm ▸ positive q)
    have hqp := least q (Finset.mem_sigma.mp hq).2 p.2 (he ▸ positive p)
    have hi := e.injective (le_antisymm hpq hqp)
    have hm : p.1 = q.1 := by rw [← recover p, ← recover q, he, hi]
    exact Sigma.ext hm (heq_of_eq hi)
  · intro u hu
    obtain ⟨hdeg, hpred⟩ := mem_monomialColexSuccessors.mp hu
    have hne : u.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      have hz := Finsupp.support_eq_empty.mp h
      simp only [hz, map_zero] at hdeg
      omega
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image u.support e hne
    have hip : 1 ≤ u i := by
      have := Finsupp.mem_support_iff.mp hi
      omega
    let m := u - Finsupp.single i 1
    refine ⟨⟨m, i⟩, Finset.mem_sigma.mpr ⟨hpred i hip, ?_⟩, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun j hj => hmin j ?_⟩
      have hpos := Finsupp.mem_support_iff.mp hj
      have hle := (show m ≤ u from tsub_le_self) j
      exact Finsupp.mem_support_iff.mpr fun hz =>
        hpos (Nat.eq_zero_of_le_zero (hz ▸ hle))
    · exact tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hip)

#print axioms card_monomialColexSuccessors_eq_sum_aux

/-- Evaluate the sum of least-variable insertion weights of an initial segment.
Source: Macaulay, Proc. London Math. Soc. (2) 26 (1927), 531–555. -/
theorem sum_monomialColexExtensionWeight_eq_gotzmann_aux {σ : Type*} [Fintype σ]
    (e : σ ≃ Fin (Fintype.card σ)) (d s : ℕ) (a : Fin s → ℕ)
    (ha : Antitone a) (hs : s ≤ d) (hd : 0 < d)
    (B : Finset (σ →₀ ℕ)) (hB : ∀ m ∈ B, m.degree = d)
    (hinit : IsMonomialColexInitial e d B) (hcard : B.card = gotzmannExpansionValue a d) :
    (∑ m ∈ B, monomialColexExtensionWeight e m) = gotzmannExpansionValue a (d + 1) := by
  classical
  obtain ⟨p, har, hcross, hmem, hdisj⟩ :=
    monomialColexInitial_binomial_blocks e d s a ha hs hd B hB hinit hcard
  let base (i : Fin s) := ∑ j : Fin s, if j < i then Finsupp.single (p j) 1 else 0
  let block (i : Fin s) := monomialColexBlock e (a i) (d - i.val) (base i)
  have he : B = Finset.univ.biUnion block := by
    ext m
    simpa only [Finset.mem_biUnion, Finset.mem_univ, true_and] using hmem m
  rw [he, Finset.sum_biUnion (fun i _ j _ h => hdisj i j h), gotzmannExpansionValue]
  apply Finset.sum_congr rfl
  intro i _
  have hi := i.isLt
  have hpref : ∀ j ∈ (base i).support, a i < (e j).val := by
    intro j hj
    by_contra h
    apply Finsupp.mem_support_iff.mp hj
    simp only [base, Finset.sum_apply', apply_ite, Finsupp.zero_apply]
    apply Finset.sum_eq_zero
    intro l _
    by_cases hl : l < i
    · rw [if_pos hl]
      apply Finsupp.single_eq_of_ne
      intro heq
      apply h
      rw [heq]
      exact hcross i l hl
    · rw [if_neg hl, Finsupp.zero_apply]
  change (∑ m ∈ monomialColexBlock e (a i) (d - i.val) (base i),
    monomialColexExtensionWeight e m) = _
  rw [sum_monomialColexBlock_extensionWeight e (a i) (d - i.val) (base i)
    (har i) (by omega) hpref]
  rw [show d - i.val + a i + 1 = d + 1 + a i - i.val by omega]

#print axioms sum_monomialColexExtensionWeight_eq_gotzmann_aux

end HodgeLean.Foundations.Library.Hilbert
