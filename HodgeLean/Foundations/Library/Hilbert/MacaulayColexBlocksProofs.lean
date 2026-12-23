module

public import HodgeLean.Foundations.Library.Hilbert.MacaulayColexBlocksDefs
import Mathlib.Combinatorics.Colex
import Mathlib.Order.PiLex
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.NatCard
import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

namespace HodgeLean.Foundations.Library.Hilbert

private theorem mem_degreeSlice {σ : Type*} [Fintype σ] {m : σ →₀ ℕ} {r : ℕ} :
    m ∈ monomialDegreeSlice σ r ↔ m.degree = r := by
  rw [monomialDegreeSlice, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

private theorem card_degreeSlice {σ : Type*} [Fintype σ] (r : ℕ) :
    (monomialDegreeSlice σ r).card = (Fintype.card σ + r - 1).choose r := by
  classical
  let equiv : (monomialDegreeSlice σ r) ≃ Sym σ r :=
    { toFun := fun m => ⟨m.val.toMultiset, by
        rw [Finsupp.card_toMultiset]
        exact mem_degreeSlice.mp m.property⟩
      invFun := fun m => ⟨Multiset.toFinsupp m.val, by
        apply mem_degreeSlice.mpr
        exact (Multiset.toFinsupp_sum_eq m.val).trans m.property⟩
      left_inv := fun m => Subtype.ext (Finsupp.toMultiset_toFinsupp m.val)
      right_inv := fun m => Subtype.ext (Multiset.toFinsupp_toMultiset m.val) }
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr equiv,
    Sym.natCard_sym_eq_choose, Nat.card_eq_fintype_card]

private theorem card_colexBlock {σ : Type*} [Fintype σ]
    (e : σ ≃ Fin (Fintype.card σ)) {k : ℕ} (hk : k < Fintype.card σ)
    (r : ℕ) (prefixMonomial : σ →₀ ℕ) :
    (monomialColexBlock e k r prefixMonomial).card = (r + k).choose k := by
  classical
  let bound : Fin (Fintype.card σ) := ⟨k, hk⟩
  let alphabet := Finset.Iic bound
  let inc : alphabet ↪ σ :=
    (Function.Embedding.subtype _).trans e.symm.toEmbedding
  let B := (monomialDegreeSlice σ r).filter (fun m => ∀ j ∈ m.support, (e j).val ≤ k)
  change (B.image (prefixMonomial + ·)).card = _
  rw [Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h)]
  have hdeg (m : alphabet →₀ ℕ) : (m.embDomain inc).degree = m.degree := by
    simp only [Finsupp.degree_apply, Finsupp.support_embDomain, Finset.sum_map,
      Finsupp.embDomain_apply_self]
  have hbound : ∀ j : σ, j ∈ Set.range inc ↔ (e j).val ≤ k := by
    intro j
    constructor
    · rintro ⟨i, rfl⟩
      change e (e.symm i.val) ≤ bound
      rw [Equiv.apply_symm_apply]
      exact Finset.mem_Iic.mp i.property
    · intro hj
      exact ⟨⟨e j, Finset.mem_Iic.mpr hj⟩, e.symm_apply_apply j⟩
  have hcard : B.card = (monomialDegreeSlice alphabet r).card := by
    symm
    apply Finset.card_bij (fun m _ => m.embDomain inc)
    · intro m hm
      apply Finset.mem_filter.mpr
      refine ⟨?_, fun j hj => (hbound j).mp ?_⟩
      · simpa only [monomialDegreeSlice, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hdeg] using hm
      · rw [Finsupp.support_embDomain, Finset.mem_map] at hj
        obtain ⟨i, _, he⟩ := hj
        exact ⟨i, he⟩
    · intro m _ n _ h
      exact Finsupp.embDomain_injective inc h
    · intro m hm
      obtain ⟨hmdeg, hmsupp⟩ := Finset.mem_filter.mp hm
      have hsub : ↑m.support ⊆ Set.range inc := fun j hj => (hbound j).mpr (hmsupp j hj)
      refine ⟨m.comapDomain inc inc.injective.injOn, ?_, Finsupp.embDomain_comapDomain hsub⟩
      have h := hdeg (m.comapDomain inc inc.injective.injOn)
      rw [Finsupp.embDomain_comapDomain hsub] at h
      simpa only [monomialDegreeSlice, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, ← h] using hmdeg
  have halphabet : Fintype.card alphabet = k + 1 := by
    rw [Fintype.card_coe, Fin.card_Iic]
  rw [hcard, card_degreeSlice, halphabet, show k + 1 + r - 1 = r + k by omega]
  exact Nat.choose_symm_add

private theorem colexInitial_eq_of_card_eq {σ : Type*} [Fintype σ]
    (e : σ ≃ Fin (Fintype.card σ)) {d : ℕ} {A B : Finset (σ →₀ ℕ)}
    (hA : ∀ m ∈ A, m.degree = d) (hB : ∀ m ∈ B, m.degree = d)
    (oldA : IsMonomialColexInitial e d A) (oldB : IsMonomialColexInitial e d B)
    (hc : A.card = B.card) : A = B := by
  classical
  by_contra hne
  have hab : ¬ A ⊆ B := fun h => hne (Finset.eq_of_subset_of_card_le h hc.ge)
  have hba : ¬ B ⊆ A := fun h => hne (Finset.eq_of_subset_of_card_le h hc.le).symm
  obtain ⟨a, ha, ha'⟩ := Finset.not_subset.mp hab
  obtain ⟨b, hb, hb'⟩ := Finset.not_subset.mp hba
  let key (m : σ →₀ ℕ) : Colex (Fin (Fintype.card σ) → ℕ) :=
    toColex (fun j => m (e.symm j))
  have hcmp {u v : σ →₀ ℕ} (h : key u < key v) :
      ∃ i : σ, u i < v i ∧ ∀ j, e i < e j → u j = v j := by
    change Pi.Lex (· > ·) (· < ·) (ofColex (key u)) (ofColex (key v)) at h
    obtain ⟨i, hagree, hi⟩ := h
    refine ⟨e.symm i, hi, fun j hj => ?_⟩
    have hj' : e j > i := by simpa only [Equiv.apply_symm_apply] using hj
    simpa only [key, ofColex_toColex, Equiv.symm_apply_apply] using hagree (e j) hj'
  rcases lt_trichotomy (key a) (key b) with h | h | h
  · exact ha' (oldB b hb a (hA a ha) (hcmp h))
  · have heq : a = b := by
      ext i
      have hi := congrArg (fun f : Colex (Fin (Fintype.card σ) → ℕ) => ofColex f (e i)) h
      simpa only [key, ofColex_toColex, Equiv.symm_apply_apply] using hi
    exact ha' (heq.symm ▸ hb)
  · exact hb' (oldA a ha b (hB b hb) (hcmp h))

private theorem colexRankBound_downward {σ : Type*} [Fintype σ]
    (e : σ ≃ Fin (Fintype.card σ)) {k : ℕ} {u v : σ →₀ ℕ}
    (hv : ∀ j ∈ v.support, (e j).val ≤ k)
    (h : ∃ i, u i < v i ∧ ∀ j, e i < e j → u j = v j) :
    ∀ j ∈ u.support, (e j).val ≤ k := by
  obtain ⟨i, hi, he⟩ := h
  have hik := hv i (Finsupp.mem_support_iff.mpr (by omega))
  intro j hj
  by_contra h
  have hej := he j (show (e i).val < (e j).val from lt_of_le_of_lt hik (Nat.lt_of_not_ge h))
  exact h (hv j (Finsupp.mem_support_iff.mpr (fun hz => Finsupp.mem_support_iff.mp hj (hej.trans hz))))

private theorem colexBlock_zero_initial {σ : Type*} [Fintype σ]
    (e : σ ≃ Fin (Fintype.card σ)) (k r : ℕ) :
    IsMonomialColexInitial e r (monomialColexBlock e k r 0) := by
  classical
  have mem (m : σ →₀ ℕ) : m ∈ monomialColexBlock e k r 0 ↔
      m.degree = r ∧ ∀ j ∈ m.support, (e j).val ≤ k := by
    simp only [monomialColexBlock, zero_add, Finset.image_id', Finset.mem_filter, mem_degreeSlice]
  intro v hv u hu hlt
  exact (mem u).mpr ⟨hu, colexRankBound_downward e ((mem v).mp hv).2 hlt⟩

open scoped Classical in
private theorem colexJoin_initial {σ : Type*} [Fintype σ]
    (e : σ ≃ Fin (Fintype.card σ)) (k r : ℕ) (x : σ) (hx : (e x).val = k + 1)
    (T : Finset (σ →₀ ℕ)) (hT : IsMonomialColexInitial e r T)
    (hbound : ∀ m ∈ T, ∀ j ∈ m.support, (e j).val ≤ k + 1) :
    IsMonomialColexInitial e (r + 1)
      (monomialColexBlock e k (r + 1) 0 ∪ T.image (Finsupp.single x 1 + ·)) := by
  classical
  intro v hv u hu hlt
  rcases Finset.mem_union.mp hv with hv | hv
  · exact Finset.mem_union_left _ (colexBlock_zero_initial e k (r + 1) v hv u hu hlt)
  · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hv
    have hvm : ∀ j ∈ (Finsupp.single x 1 + m).support, (e j).val ≤ k + 1 := by
      intro j hj
      by_cases h : j = x
      · exact h ▸ hx.le
      · apply hbound m hm j
        simpa only [Finsupp.mem_support_iff, Finsupp.add_apply,
          Finsupp.single_eq_of_ne h, zero_add] using hj
    have hum := colexRankBound_downward e hvm hlt
    by_cases hux : u x = 0
    · apply Finset.mem_union_left
      apply Finset.mem_image.mpr
      refine ⟨u, Finset.mem_filter.mpr ⟨mem_degreeSlice.mpr hu, ?_⟩, zero_add _⟩
      intro j hj
      have hne : j ≠ x := fun he => Finsupp.mem_support_iff.mp hj (he ▸ hux)
      have hrank : (e j).val ≠ k + 1 :=
        fun h => hne (e.injective (Fin.ext (h.trans hx.symm)))
      have := hum j hj
      omega
    · have hle : Finsupp.single x 1 ≤ u := Finsupp.single_le_iff.mpr (by omega)
      let w := u - Finsupp.single x 1
      have hw : Finsupp.single x 1 + w = u :=
        by rw [add_comm, tsub_add_cancel_of_le hle]
      rw [← hw, map_add, Finsupp.degree_single] at hu
      obtain ⟨i, hi, he⟩ := hlt
      rw [← hw, Finsupp.add_apply, Finsupp.add_apply, add_lt_add_iff_left] at hi
      have hagree : ∀ j, e i < e j → w j = m j := by
        intro j hj
        have h := he j hj
        rwa [← hw, Finsupp.add_apply, Finsupp.add_apply, add_right_inj] at h
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨w, hT m hm w (by omega) ⟨i, hi, hagree⟩, hw⟩)

private theorem colexBlock_mem_data {σ : Type*} [Fintype σ]
    (e : σ ≃ Fin (Fintype.card σ)) {k r : ℕ} {base m : σ →₀ ℕ}
    (hm : m ∈ monomialColexBlock e k r base) :
    ∃ t : σ →₀ ℕ, t.degree = r ∧ (∀ j ∈ t.support, (e j).val ≤ k) ∧ base + t = m := by
  classical
  obtain ⟨t, ht, he⟩ := Finset.mem_image.mp hm
  exact ⟨t, mem_degreeSlice.mp (Finset.mem_filter.mp ht).1, (Finset.mem_filter.mp ht).2, he⟩

open scoped Classical in
private theorem colexBlock_add_base {σ : Type*} [Fintype σ]
    (e : σ ≃ Fin (Fintype.card σ)) (k r : ℕ) (base extra : σ →₀ ℕ) :
    monomialColexBlock e k r (extra + base) =
      (monomialColexBlock e k r base).image (extra + ·) := by
  classical
  simp only [monomialColexBlock, Finset.image_image]
  congr 1
  funext t
  exact add_assoc extra base t

private noncomputable def colexPrefix {σ : Type*} {s : ℕ} (p : Fin s → σ) (i : Fin s) :
    σ →₀ ℕ :=
  ∑ j : Fin s, if j < i then Finsupp.single (p j) 1 else 0

private theorem colexPrefix_degree {σ : Type*} {s : ℕ} (p : Fin s → σ) (i : Fin s) :
    (colexPrefix p i).degree = i.val := by
  rw [colexPrefix, map_sum]
  simp only [apply_ite, Finsupp.degree_single, map_zero]
  calc
    (∑ j : Fin s, if j < i then 1 else 0) = ∑ _j ∈ Finset.Iio i, 1 := by
      rw [← Finset.filter_gt_eq_Iio, Finset.sum_filter]
    _ = i.val := by rw [Finset.sum_const, smul_eq_mul, mul_one, Fin.card_Iio]

private theorem colexPrefix_succ {σ : Type*} {s : ℕ} (p : Fin (s + 1) → σ) (i : Fin s) :
    colexPrefix p i.succ = Finsupp.single (p 0) 1 + colexPrefix (p ∘ Fin.succ) i := by
  rw [colexPrefix, Fin.sum_univ_succ, colexPrefix]
  have hz : (0 : Fin (s + 1)) < i.succ := by
    change 0 < i.val + 1
    omega
  simp only [hz, if_true, Fin.succ_lt_succ_iff, Function.comp_apply]

private theorem colexPrefix_zero {σ : Type*} {s : ℕ} (p : Fin (s + 1) → σ) :
    colexPrefix p 0 = 0 := by
  have h (j : Fin (s + 1)) : ¬ j < 0 := not_lt_of_ge (Fin.zero_le j)
  simp only [colexPrefix, h, if_false, Finset.sum_const_zero]

open scoped Classical in
private theorem colexBlock_family_initial {σ : Type*} [Fintype σ]
    (e : σ ≃ Fin (Fintype.card σ)) (s d : ℕ) (a : Fin s → ℕ) (p : Fin s → σ)
    (hs : s ≤ d) (ha : Antitone a)
    (hp : ∀ i : Fin s, i.val + 1 < s → (e (p i)).val = a i + 1) :
    IsMonomialColexInitial e d
      (Finset.univ.biUnion fun i : Fin s => monomialColexBlock e (a i) (d - i.val)
        (colexPrefix p i)) := by
  classical
  induction s generalizing d with
  | zero =>
    intro v hv
    obtain ⟨i, _, _⟩ := Finset.mem_biUnion.mp hv
    exact Fin.elim0 i
  | succ s ih =>
    let T := Finset.univ.biUnion fun i : Fin s =>
      monomialColexBlock e (a i.succ) (d - 1 - i.val) (colexPrefix (p ∘ Fin.succ) i)
    have hsplit :
        (Finset.univ.biUnion fun i : Fin (s + 1) =>
          monomialColexBlock e (a i) (d - i.val) (colexPrefix p i)) =
        monomialColexBlock e (a 0) d 0 ∪ T.image (Finsupp.single (p 0) 1 + ·) := by
      have hzero : monomialColexBlock e (a 0) (d - (0 : Fin (s + 1)).val) (colexPrefix p 0) =
          monomialColexBlock e (a 0) d 0 := by
        rw [Fin.val_zero, Nat.sub_zero, colexPrefix_zero]
      have hsucc (i : Fin s) :
          monomialColexBlock e (a i.succ) (d - i.succ.val) (colexPrefix p i.succ) =
            (monomialColexBlock e (a i.succ) (d - 1 - i.val)
              (colexPrefix (p ∘ Fin.succ) i)).image (Finsupp.single (p 0) 1 + ·) := by
        rw [colexPrefix_succ, show d - i.succ.val = d - 1 - i.val by
          rw [Fin.val_succ]
          omega]
        exact colexBlock_add_base _ _ _ _ _
      ext m
      constructor
      · intro hm
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hm
        refine Fin.cases (motive := fun i =>
          m ∈ monomialColexBlock e (a i) (d - i.val) (colexPrefix p i) → _) ?_ ?_ i hi
        · intro h
          exact Finset.mem_union_left _ (hzero ▸ h)
        · intro j hj
          rw [hsucc] at hj
          obtain ⟨t, ht, het⟩ := Finset.mem_image.mp hj
          exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨t, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ht⟩, het⟩)
      · intro hm
        rcases Finset.mem_union.mp hm with hm | hm
        · exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, hzero.symm ▸ hm⟩
        · obtain ⟨t, ht, het⟩ := Finset.mem_image.mp hm
          obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ht
          exact Finset.mem_biUnion.mpr ⟨i.succ, Finset.mem_univ _,
            (hsucc i).symm ▸ Finset.mem_image.mpr ⟨t, hi, het⟩⟩
    rw [hsplit]
    by_cases hz : s = 0
    · subst s
      have hempty : T = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro m hm
        obtain ⟨i, _, _⟩ := Finset.mem_biUnion.mp hm
        exact Fin.elim0 i
      simpa only [hempty, Finset.image_empty, Finset.union_empty] using
        colexBlock_zero_initial e (a 0) d
    · have hT : IsMonomialColexInitial e (d - 1) T := by
        apply ih (d - 1) (a ∘ Fin.succ) (p ∘ Fin.succ) (by omega)
        · exact ha.comp_monotone (fun _ _ h => Fin.succ_le_succ_iff.mpr h)
        · intro i hi
          exact hp i.succ (by simp only [Fin.val_succ]; omega)
      have hx := hp 0 (by simp only [Fin.val_zero]; omega)
      have hbound : ∀ m ∈ T, ∀ j ∈ m.support, (e j).val ≤ a 0 + 1 := by
        intro m hm j hj
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hm
        obtain ⟨t, _, ht, rfl⟩ := colexBlock_mem_data e hi
        by_contra h
        have htj : t j = 0 := Finsupp.notMem_support_iff.mp fun hj =>
          h ((ht j hj).trans (Nat.le_succ_of_le (ha (Fin.zero_le i.succ))))
        apply Finsupp.mem_support_iff.mp hj
        rw [Finsupp.add_apply, htj, add_zero, colexPrefix, Finset.sum_apply']
        apply Finset.sum_eq_zero
        intro l _
        by_cases hl : l < i
        · rw [if_pos hl]
          apply Finsupp.single_eq_of_ne
          change j ≠ p l.succ
          intro he
          apply h
          have hlrank := hp l.succ (by
            have := i.isLt
            simp only [Fin.val_succ]
            have hli : l.val < i.val := hl
            omega)
          rw [he, hlrank]
          exact Nat.succ_le_succ (ha (Fin.zero_le l.succ))
        · rw [if_neg hl, Finsupp.zero_apply]
      simpa only [show d - 1 + 1 = d by omega] using
        colexJoin_initial e (a 0) (d - 1) (p 0) hx T hT hbound

/-- Partition the colex initial segment into the blocks of its binomial expansion.
Source: Macaulay, Proc. London Math. Soc. (2) 26 (1927), 531–555. -/
theorem monomialColexInitial_binomial_blocks_aux {σ : Type*} [Fintype σ]
    (e : σ ≃ Fin (Fintype.card σ)) (d s : ℕ) (a : Fin s → ℕ)
    (_ha : Antitone a) (_hs : s ≤ d) (_hd : 0 < d)
    (B : Finset (σ →₀ ℕ)) (_hB : ∀ m ∈ B, m.degree = d)
    (_hinit : IsMonomialColexInitial e d B) (_hcard : B.card = gotzmannExpansionValue a d) :
    ∃ p : Fin s → σ,
      let block := fun i : Fin s => monomialColexBlock e (a i) (d - i.val)
        (∑ j : Fin s, if j < i then Finsupp.single (p j) 1 else 0)
      (∀ i, a i < Fintype.card σ) ∧
      (∀ i j, j < i → a i < (e (p j)).val) ∧
      (∀ m, m ∈ B ↔ ∃ i, m ∈ block i) ∧
      (∀ i j, i ≠ j → Disjoint (block i) (block j)) := by
  classical
  cases s with
  | zero =>
    have he : B.card = 0 := by
      simpa only [gotzmannExpansionValue, Finset.univ_eq_empty, Finset.sum_empty] using _hcard
    have hempty := Finset.card_eq_zero.mp he
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_, fun i => Fin.elim0 i⟩
    intro m
    simp only [hempty, Finset.notMem_empty, false_iff]
    exact fun ⟨i, _⟩ => Fin.elim0 i
  | succ s =>
    have hcap : B.card ≤ (Fintype.card σ + d - 1).choose d :=
      (Finset.card_le_card fun m hm => mem_degreeSlice.mpr (_hB m hm)).trans_eq
        (card_degreeSlice (σ := σ) d)
    have hhead : (d + a 0).choose d ≤ B.card := by
      rw [_hcard, gotzmannExpansionValue, Fin.sum_univ_succ, Fin.val_zero, Nat.sub_zero,
        Nat.choose_symm_add (a := d)]
      exact Nat.le_add_right _ _
    have hk : a 0 < Fintype.card σ := by
      by_contra h
      have hlt : (Fintype.card σ + d - 1).choose d < (d + a 0).choose d := by
        cases hσ : Fintype.card σ with
        | zero =>
          rw [zero_add, Nat.choose_eq_zero_of_lt (by omega : d - 1 < d)]
          exact Nat.choose_pos (by omega)
        | succ n =>
          have hmono := Nat.choose_le_choose d (show n + d + 1 ≤ d + a 0 by omega)
          apply lt_of_lt_of_le _ hmono
          obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
          rw [show n + 1 + (t + 1) - 1 = n + (t + 1) by omega,
            show n + (t + 1) + 1 = (n + (t + 1)).succ by omega, Nat.choose_succ_succ (n + (t + 1)) t]
          have := Nat.choose_pos (show t ≤ n + (t + 1) by omega)
          omega
      exact (not_lt_of_ge (hhead.trans hcap)) hlt
    have hroom : s ≠ 0 → a 0 + 1 < Fintype.card σ := by
      intro hpos
      by_contra h
      have hexact : Fintype.card σ + d - 1 = d + a 0 := by omega
      have htail : 0 < ∑ i : Fin s, (d + a i.succ - i.succ.val).choose (a i.succ) := by
        let j : Fin s := ⟨0, Nat.pos_of_ne_zero hpos⟩
        have hterm : 0 < (d + a j.succ - j.succ.val).choose (a j.succ) :=
          Nat.choose_pos (by have := j.succ.isLt; omega)
        exact hterm.trans_le (Finset.single_le_sum
          (f := fun i : Fin s => (d + a i.succ - i.succ.val).choose (a i.succ))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
      rw [_hcard, gotzmannExpansionValue, Fin.sum_univ_succ, Fin.val_zero, Nat.sub_zero,
        hexact, Nat.choose_symm_add (a := d)] at hcap
      omega
    have ha0 (i : Fin (s + 1)) : a i ≤ a 0 := _ha (Fin.zero_le i)
    have har (i : Fin (s + 1)) : a i < Fintype.card σ := (ha0 i).trans_lt hk
    let p (i : Fin (s + 1)) := e.symm
      (if hi : i.val + 1 < s + 1 then
        ⟨a i + 1, (Nat.succ_le_succ (ha0 i)).trans_lt (hroom (by omega))⟩
      else ⟨a i, har i⟩)
    have hp (i : Fin (s + 1)) (hi : i.val + 1 < s + 1) :
        (e (p i)).val = a i + 1 := by
      simp only [p, Equiv.apply_symm_apply, dif_pos hi]
    have hcross (i j : Fin (s + 1)) (hji : j < i) : a i < (e (p j)).val := by
      have hj : j.val < i.val := hji
      have hi := i.isLt
      rw [hp j (by omega)]
      exact Nat.lt_succ_of_le (_ha hji.le)
    let block (i : Fin (s + 1)) := monomialColexBlock e (a i) (d - i.val)
      (colexPrefix p i)
    have hdisj_lt (i j : Fin (s + 1)) (hij : i < j) : Disjoint (block i) (block j) := by
      apply Finset.disjoint_left.mpr
      intro m hmi hmj
      obtain ⟨u, _, hu, hui⟩ := colexBlock_mem_data e hmi
      obtain ⟨v, _, _, hvj⟩ := colexBlock_mem_data e hmj
      have huz : u (p i) = 0 := Finsupp.notMem_support_iff.mp fun h =>
        (not_le_of_gt (hp i (by have := j.isLt; have : i.val < j.val := hij; omega) ▸
          Nat.lt_succ_self (a i))) (hu _ h)
      have hlt : colexPrefix p i (p i) < colexPrefix p j (p i) := by
        simp only [colexPrefix, Finset.sum_apply', apply_ite, Finsupp.zero_apply]
        apply Finset.sum_lt_sum
        · intro l _
          by_cases hl : l < i
          · rw [if_pos hl, if_pos (hl.trans hij)]
          · rw [if_neg hl]
            exact Nat.zero_le _
        · refine ⟨i, Finset.mem_univ _, ?_⟩
          rw [if_neg (lt_irrefl _), if_pos hij, Finsupp.single_eq_same]
          exact Nat.zero_lt_succ _
      have he := congrArg (fun w : σ →₀ ℕ => w (p i)) (hui.trans hvj.symm)
      simp only [Finsupp.add_apply, huz, add_zero] at he
      omega
    have hdisj (i j : Fin (s + 1)) (hne : i ≠ j) : Disjoint (block i) (block j) :=
      (lt_or_gt_of_ne hne).elim (hdisj_lt i j) (fun h => (hdisj_lt j i h).symm)
    let I := Finset.univ.biUnion block
    have hIdeg : ∀ m ∈ I, m.degree = d := by
      intro m hm
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hm
      obtain ⟨t, ht, _, rfl⟩ := colexBlock_mem_data e hi
      rw [map_add, colexPrefix_degree, ht, Nat.add_sub_of_le (by have := i.isLt; omega)]
    have hIcard : I.card = gotzmannExpansionValue a d := by
      change (Finset.univ.biUnion block).card = _
      rw [Finset.card_biUnion (fun i _ j _ h => hdisj i j h), gotzmannExpansionValue]
      apply Finset.sum_congr rfl
      intro i _
      change (monomialColexBlock e (a i) (d - i.val) (colexPrefix p i)).card = _
      rw [card_colexBlock e (har i), show d - i.val + a i = d + a i - i.val by
        have := i.isLt
        omega]
    have he : B = I := colexInitial_eq_of_card_eq e _hB hIdeg _hinit
      (colexBlock_family_initial e (s + 1) d a p _hs _ha hp) (_hcard.trans hIcard.symm)
    refine ⟨p, har, hcross, ?_, hdisj⟩
    intro m
    rw [he]
    change m ∈ Finset.univ.biUnion block ↔ ∃ i, m ∈ block i
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]


#print axioms monomialColexInitial_binomial_blocks_aux

/-- Count least-variable insertions within one fixed-prefix block.
Source: Macaulay, Proc. London Math. Soc. (2) 26 (1927), 531–555. -/
theorem sum_monomialColexBlock_extensionWeight_aux {σ : Type*} [Fintype σ]
    (e : σ ≃ Fin (Fintype.card σ)) (k r : ℕ) (prefixMonomial : σ →₀ ℕ)
    (_hk : k < Fintype.card σ) (_hr : 0 < r)
    (_hprefix : ∀ j ∈ prefixMonomial.support, k < (e j).val) :
    (∑ m ∈ monomialColexBlock e k r prefixMonomial, monomialColexExtensionWeight e m) =
      (r + k + 1).choose k := by
  classical
  let C := monomialColexBlock e k r prefixMonomial
  let choices (m : σ →₀ ℕ) := Finset.univ.filter fun i => ∀ j ∈ m.support, e i ≤ e j
  change (∑ m ∈ C, (choices m).card) = _
  rw [← Finset.card_sigma, show r + k + 1 = r + 1 + k by omega,
    ← card_colexBlock e _hk (r + 1) prefixMonomial]
  let insertVar (p : Σ _ : σ →₀ ℕ, σ) := p.1 + Finsupp.single p.2 1
  have support_add (u v : σ →₀ ℕ) (j : σ) :
      j ∈ (u + v).support ↔ j ∈ u.support ∨ j ∈ v.support := by
    simp only [Finsupp.mem_support_iff, Finsupp.add_apply]
    omega
  have least (p : Σ _ : σ →₀ ℕ, σ) (hp : p.2 ∈ choices p.1)
      (j : σ) (hj : j ∈ (insertVar p).support) : e p.2 ≤ e j := by
    rcases (support_add _ _ _).mp hj with h | h
    · exact (Finset.mem_filter.mp hp).2 j h
    · have he : j = p.2 := ((Finsupp.mem_support_single _ _ _).mp h).1
      rw [he]
  have positive (p : Σ _ : σ →₀ ℕ, σ) : p.2 ∈ (insertVar p).support :=
    (support_add _ _ _).mpr (Or.inr (Finsupp.mem_support_iff.mpr
      (by rw [Finsupp.single_eq_same]; exact Nat.one_ne_zero)))
  apply Finset.card_bij (fun p _ => insertVar p)
  · intro p hp
    obtain ⟨hm, hi⟩ := Finset.mem_sigma.mp hp
    obtain ⟨t, htdeg, ht, hpref⟩ := colexBlock_mem_data e hm
    have hne : t.support.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [Finsupp.support_eq_empty.mp h, map_zero] at htdeg
      omega
    obtain ⟨j, hj⟩ := hne
    have hle : (e p.2).val ≤ k :=
      (show (e p.2).val ≤ (e j).val from
        (Finset.mem_filter.mp hi).2 j (hpref ▸ (support_add _ _ _).mpr (Or.inr hj))).trans
        (ht j hj)
    apply Finset.mem_image.mpr
    refine ⟨t + Finsupp.single p.2 1, Finset.mem_filter.mpr ⟨mem_degreeSlice.mpr ?_, ?_⟩, ?_⟩
    · rw [map_add, htdeg, Finsupp.degree_single]
    · intro j hj
      rcases (support_add _ _ _).mp hj with hj | hj
      · exact ht j hj
      · have he : j = p.2 := ((Finsupp.mem_support_single _ _ _).mp hj).1
        exact he.symm ▸ hle
    · rw [← add_assoc, hpref]
  · intro p hp q hq he
    have hpq := least p (Finset.mem_sigma.mp hp).2 q.2 (he.symm ▸ positive q)
    have hqp := least q (Finset.mem_sigma.mp hq).2 p.2 (he ▸ positive p)
    have hi := e.injective (le_antisymm hpq hqp)
    have hm : p.1 = q.1 := by
      dsimp [insertVar] at he
      rw [hi] at he
      exact add_right_cancel he
    exact Sigma.ext hm (heq_of_eq hi)
  · intro m hm
    obtain ⟨t, htdeg, ht, rfl⟩ := colexBlock_mem_data e hm
    have hne : t.support.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [Finsupp.support_eq_empty.mp h, map_zero] at htdeg
      omega
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image t.support e hne
    have hle : Finsupp.single i 1 ≤ t := Finsupp.single_le_iff.mpr (by
      have := Finsupp.mem_support_iff.mp hi
      omega)
    let w := t - Finsupp.single i 1
    have hw : w + Finsupp.single i 1 = t := tsub_add_cancel_of_le hle
    have hwSupport : w.support ⊆ t.support :=
      Finsupp.support_mono (show w ≤ t from tsub_le_self)
    refine ⟨⟨prefixMonomial + w, i⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, ?_⟩
    · apply Finset.mem_image.mpr
      refine ⟨w, Finset.mem_filter.mpr ⟨mem_degreeSlice.mpr ?_, fun j hj => ht j (hwSupport hj)⟩, rfl⟩
      have h := congrArg (fun m : σ →₀ ℕ => m.degree) hw
      rw [map_add, Finsupp.degree_single, htdeg] at h
      omega
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩
      rcases (support_add _ _ _).mp hj with hj | hj
      · change (e i).val ≤ (e j).val
        exact (ht i hi).trans (_hprefix j hj).le
      · exact hmin j (hwSupport hj)
    · exact (add_assoc _ _ _).trans (congrArg (prefixMonomial + ·) hw)

#print axioms sum_monomialColexBlock_extensionWeight_aux

end HodgeLean.Foundations.Library.Hilbert
