module

public import HodgeLean.Foundations.Library.Hilbert.MacaulayUpperShadowDefs
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Order
import Mathlib.Order.PiLex

@[expose] public section

namespace HodgeLean.Foundations.Library.Hilbert

private theorem memDegreeSlice {σ : Type*} [Fintype σ] {d : ℕ} {m : σ →₀ ℕ} :
    m ∈ monomialDegreeSlice σ d ↔ m.degree = d := by
  rw [monomialDegreeSlice, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

/-- Choose the initial segment of a prescribed size in the degree slice.
Source: Clements and Lindström, J. Combinatorial Theory 7 (1969), 230–238, the segment operator L. -/
theorem exists_monomialColexInitial_card_eq_aux {σ : Type*} [Fintype σ]
    (e : σ ≃ Fin (Fintype.card σ)) (d k : ℕ)
    (hk : k ≤ (monomialDegreeSlice σ d).card) :
    ∃ I : Finset (σ →₀ ℕ), I.card = k ∧ (∀ m ∈ I, m.degree = d) ∧
      IsMonomialColexInitial e d I := by
  classical
  let key (m : σ →₀ ℕ) : Colex (Fin (Fintype.card σ) → ℕ) :=
    toColex (fun j => m (e.symm j))
  have keyInjective : Function.Injective key := by
    intro u v huv
    ext i
    have h := congrArg (fun f : Colex (Fin (Fintype.card σ) → ℕ) => ofColex f (e i)) huv
    simpa only [key, ofColex_toColex, Equiv.symm_apply_apply] using h
  let compareKeys (u v : σ →₀ ℕ) := key u ≤ key v
  letI : DecidableRel compareKeys := fun _ _ => Classical.propDecidable _
  letI : IsTrans (σ →₀ ℕ) compareKeys := ⟨fun _ _ _ => le_trans⟩
  letI : Std.Antisymm compareKeys := ⟨fun _ _ huv hvu => keyInjective (le_antisymm huv hvu)⟩
  letI : Std.Total compareKeys := ⟨fun u v => le_total (key u) (key v)⟩
  let slice := monomialDegreeSlice σ d
  let ordered := slice.sort compareKeys
  have hlength : k ≤ ordered.length := by
    simpa only [ordered, Finset.length_sort] using hk
  have hsorted : ordered.Pairwise compareKeys := slice.pairwise_sort compareKeys
  have hnodup : ordered.Nodup := slice.sort_nodup compareKeys
  refine ⟨(ordered.take k).toFinset, ?_, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup (hnodup.sublist (List.take_sublist k ordered)),
      List.length_take, min_eq_left hlength]
  · intro m hm
    exact memDegreeSlice.mp ((slice.mem_sort compareKeys).mp
      (List.mem_of_mem_take (List.mem_toFinset.mp hm)))
  · intro v hv u hu hlt
    have huOrdered : u ∈ ordered := (slice.mem_sort compareKeys).mpr (memDegreeSlice.mpr hu)
    rw [List.mem_toFinset]
    rw [← List.take_append_drop k ordered, List.mem_append] at huOrdered
    rcases huOrdered with huTake | huDrop
    · exact huTake
    · have hle := hsorted.rel_of_mem_take_of_mem_drop (List.mem_toFinset.mp hv) huDrop
      change key v ≤ key u at hle
      obtain ⟨i, hi, hagree⟩ := hlt
      have hkey : key u < key v := by
        change Pi.Lex (· > ·) (· < ·) (ofColex (key u)) (ofColex (key v))
        refine ⟨e i, fun j hj => ?_, ?_⟩
        · exact hagree (e.symm j) (by simpa only [Equiv.apply_symm_apply] using hj)
        · simpa only [key, ofColex_toColex, Equiv.symm_apply_apply] using hi
      exact False.elim (not_lt_of_ge hle hkey)

private theorem predecessorDegree {σ : Type*} [DecidableEq σ] {d : ℕ}
    {u : σ →₀ ℕ} (hu : u.degree = d + 1) {j : σ} (hj : 1 ≤ u j) :
    (u - Finsupp.single j 1).degree = d := by
  have hsum := congrArg (fun m : σ →₀ ℕ => m.degree)
    (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hj))
  rw [map_add, Finsupp.degree_single, hu] at hsum
  exact Nat.add_right_cancel hsum

/-- Successors and the upper shadow of the lower complement partition the next slice.
Source: Clements and Lindström, J. Combinatorial Theory 7 (1969), 230–238, the operator P. -/
theorem card_monomialColexSuccessors_add_card_upperShadow_aux {σ : Type*} [Fintype σ] [DecidableEq σ]
    (d : ℕ) (B : Finset (σ →₀ ℕ)) :
    (monomialColexSuccessors d B).card +
      (monomialUpperShadow d (monomialDegreeSlice σ d \ B)).card =
        (monomialDegreeSlice σ (d + 1)).card := by
  have hsub : monomialColexSuccessors d B ⊆ monomialDegreeSlice σ (d + 1) :=
    fun _ hu => memDegreeSlice.mpr (mem_monomialColexSuccessors.mp hu).1
  have hpartition : monomialUpperShadow d (monomialDegreeSlice σ d \ B) =
      monomialDegreeSlice σ (d + 1) \ monomialColexSuccessors d B := by
    ext u
    simp only [monomialUpperShadow, Finset.mem_filter, Finset.mem_sdiff,
      memDegreeSlice, mem_monomialColexSuccessors]
    constructor
    · rintro ⟨hu, i, hi, _, hpred⟩
      exact ⟨hu, fun hs => hpred (hs.2 i hi)⟩
    · rintro ⟨hu, hs⟩
      have hex : ∃ i, 1 ≤ u i ∧ u - Finsupp.single i 1 ∉ B := by
        classical
        by_contra hn
        exact hs ⟨hu, fun i hi => by
          by_contra hpred
          exact hn ⟨i, hi, hpred⟩⟩
      obtain ⟨i, hi, hpred⟩ := hex
      exact ⟨hu, i, hi, predecessorDegree hu hi, hpred⟩
  rw [hpartition, Finset.card_sdiff_of_subset hsub]
  have hle := Finset.card_le_card hsub
  omega

-- The lex terminal segment property is preserved by taking the upper shadow.
private theorem upperShadow_terminal {σ : Type*} [Fintype σ] [DecidableEq σ]
    (e : σ ≃ Fin (Fintype.card σ)) (d : ℕ) (L : Finset (σ →₀ ℕ))
    (hL : IsMonomialColexInitial e d (monomialDegreeSlice σ d \ L)) :
    IsMonomialColexInitial e (d + 1)
      (monomialDegreeSlice σ (d + 1) \ monomialUpperShadow d L) := by
  intro v hv u hu hlt
  obtain ⟨i, hi, hagree⟩ := hlt
  simp only [Finset.mem_sdiff, memDegreeSlice] at hv ⊢
  refine ⟨hu, fun hshadow => hv.2 ?_⟩
  simp only [monomialUpperShadow, Finset.mem_filter, memDegreeSlice] at hshadow ⊢
  obtain ⟨_, j, hj, hjL⟩ := hshadow
  let a : σ →₀ ℕ := u - Finsupp.single j 1
  have ha : a.degree = d := predecessorDegree hu hj
  have transfer {k : σ} (hk : 1 ≤ v k)
      (hcmp : ∃ l : σ, a l < (v - Finsupp.single k 1 : σ →₀ ℕ) l ∧
        ∀ t, e l < e t → a t = (v - Finsupp.single k 1 : σ →₀ ℕ) t) :
      ∃ k, 1 ≤ v k ∧ v - Finsupp.single k 1 ∈ L := by
    refine ⟨k, hk, ?_⟩
    by_contra hnot
    exact (Finset.mem_sdiff.mp
      (hL _ (Finset.mem_sdiff.mpr ⟨memDegreeSlice.mpr (predecessorDegree hv.1 hk), hnot⟩)
        a ha hcmp)).2 hjL
  refine ⟨hv.1, ?_⟩
  by_cases hji : e i ≤ e j
  · have hk : 1 ≤ v j := by
      rcases lt_or_eq_of_le hji with hlt | heq
      · rw [← hagree j hlt]
        exact hj
      · have hij := e.injective heq
        subst j
        omega
    apply transfer hk
    refine ⟨i, ?_, ?_⟩
    · by_cases h : i = j
      · subst j
        simp only [a, Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      · simpa only [a, Finsupp.tsub_apply, Finsupp.single_eq_of_ne h, tsub_zero] using hi
    · intro t ht
      simp only [a, Finsupp.tsub_apply, hagree t ht]
  · have hjlt : e j < e i := lt_of_not_ge hji
    by_cases hex : ∃ k, e k < e i ∧ 1 ≤ v k
    · obtain ⟨k, hklt, hk⟩ := hex
      apply transfer hk
      refine ⟨i, ?_, fun t ht => ?_⟩
      · have hij : i ≠ j := fun h => (ne_of_gt hjlt) (congrArg e h)
        have hik : i ≠ k := fun h => (ne_of_gt hklt) (congrArg e h)
        simpa only [a, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hij,
          Finsupp.single_eq_of_ne hik, tsub_zero] using hi
      · have htj : t ≠ j := fun h => (ne_of_gt (hjlt.trans ht)) (congrArg e h)
        have htk : t ≠ k := fun h => (ne_of_gt (hklt.trans ht)) (congrArg e h)
        simp only [a, Finsupp.tsub_apply, Finsupp.single_eq_of_ne htj,
          Finsupp.single_eq_of_ne htk, tsub_zero, hagree t ht]
    · have hvi : 1 ≤ v i := by omega
      have hji' : i ≠ j := fun h => (ne_of_gt hjlt) (congrArg e h)
      let b := v - Finsupp.single i 1
      have hai : a i = u i := by
        simp only [a, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hji', tsub_zero]
      have hbi : b i = v i - 1 := by
        simp only [b, Finsupp.tsub_apply, Finsupp.single_eq_same]
      have habove (t : σ) (ht : e i < e t) : a t = b t := by
        have htj : t ≠ j := fun h => (ne_of_gt (hjlt.trans ht)) (congrArg e h)
        have hti : t ≠ i := fun h => (ne_of_gt ht) (congrArg e h)
        simp only [a, b, Finsupp.tsub_apply, Finsupp.single_eq_of_ne htj,
          Finsupp.single_eq_of_ne hti, tsub_zero, hagree t ht]
      by_cases hgap : a i < b i
      · exact transfer hvi ⟨i, hgap, habove⟩
      · have hle : b ≤ a := by
          intro t
          rcases lt_trichotomy (e t) (e i) with ht | ht | ht
          · have hz : v t = 0 := by
              by_contra hne
              exact hex ⟨t, ht, Nat.one_le_iff_ne_zero.mpr hne⟩
            simp only [b, Finsupp.tsub_apply, hz, zero_tsub, zero_le]
          · simpa only [e.injective ht] using (le_of_not_gt hgap)
          · exact (habove t ht).ge
        have hba : b = a := by
          by_contra hne
          have hdeg := Finsupp.degree_strictMono (lt_of_le_of_ne hle hne)
          rw [show b.degree = d from predecessorDegree hv.1 hvi, ha] at hdeg
          exact (lt_irrefl d) hdeg
        refine ⟨i, hvi, ?_⟩
        change b ∈ L
        rw [hba]
        exact hjL

-- A terminal segment of smaller cardinality lies inside the larger one.
private theorem terminal_subset_of_card_le {σ : Type*} [Fintype σ] [DecidableEq σ]
    (e : σ ≃ Fin (Fintype.card σ)) (d : ℕ) (A B : Finset (σ →₀ ℕ))
    (hA : A ⊆ monomialDegreeSlice σ d) (hB : B ⊆ monomialDegreeSlice σ d)
    (htermA : IsMonomialColexInitial e d (monomialDegreeSlice σ d \ A))
    (htermB : IsMonomialColexInitial e d (monomialDegreeSlice σ d \ B))
    (hcard : A.card ≤ B.card) : A ⊆ B := by
  by_contra hnot
  rw [Finset.not_subset] at hnot
  obtain ⟨a, haA, haB⟩ := hnot
  have hnotBA : ¬ B ⊆ A := by
    intro hBA
    exact haB ((Finset.eq_of_subset_of_card_le hBA hcard).symm ▸ haA)
  rw [Finset.not_subset] at hnotBA
  obtain ⟨b, hbB, hbA⟩ := hnotBA
  let key (m : σ →₀ ℕ) : Colex (Fin (Fintype.card σ) → ℕ) :=
    toColex (fun j => m (e.symm j))
  have hcmp {u v : σ →₀ ℕ} (h : key u < key v) :
      ∃ i : σ, u i < v i ∧ ∀ j, e i < e j → u j = v j := by
    change Pi.Lex (· > ·) (· < ·) (ofColex (key u)) (ofColex (key v)) at h
    obtain ⟨i, hagree, hi⟩ := h
    refine ⟨e.symm i, hi, fun j hj => ?_⟩
    have hj' : e j > i := by simpa only [Equiv.apply_symm_apply] using hj
    simpa only [key, ofColex_toColex, Equiv.symm_apply_apply] using hagree (e j) hj'
  rcases lt_trichotomy (key a) (key b) with hab | hab | hba
  · exact (Finset.mem_sdiff.mp (htermA b (Finset.mem_sdiff.mpr ⟨hB hbB, hbA⟩)
      a (memDegreeSlice.mp (hA haA)) (hcmp hab))).2 haA
  · have heq : a = b := by
      ext i
      have hi := congrArg (fun f : Colex (Fin (Fintype.card σ) → ℕ) => ofColex f (e i)) hab
      simpa only [key, ofColex_toColex, Equiv.symm_apply_apply] using hi
    exact haB (heq.symm ▸ hbB)
  · exact (Finset.mem_sdiff.mp (htermB a (Finset.mem_sdiff.mpr ⟨hA haA, haB⟩)
      b (memDegreeSlice.mp (hB hbB)) (hcmp hba))).2 hbB

-- The shadow at exponent k receives contributions from exponents k and k - 1.
private theorem mem_upperShadow_fiber {σ : Type*} [Fintype σ] [DecidableEq σ]
    (d : ℕ) (A : Finset (σ →₀ ℕ)) (i : σ) (k : ℕ) (u : σ →₀ ℕ)
    (hu : u i = k) :
    u ∈ monomialUpperShadow d A ↔ u.degree = d + 1 ∧
      ((∃ j : σ, j ≠ i ∧ 1 ≤ u j ∧
          u - Finsupp.single j 1 ∈ A.filter (fun m => m i = k)) ∨
        (1 ≤ k ∧ u - Finsupp.single i 1 ∈ A.filter (fun m => m i = k - 1))) := by
  simp only [monomialUpperShadow, Finset.mem_filter, memDegreeSlice]
  constructor
  · rintro ⟨hdegree, j, hj, hpred⟩
    refine ⟨hdegree, ?_⟩
    by_cases hji : j = i
    · subst j
      refine Or.inr ⟨hu ▸ hj, hpred, ?_⟩
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, hu]
    · refine Or.inl ⟨j, hji, hj, hpred, ?_⟩
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Ne.symm hji), tsub_zero, hu]
  · rintro ⟨hdegree, other | same⟩
    · obtain ⟨j, _, hj, hpred⟩ := other
      exact ⟨hdegree, j, hj, hpred.1⟩
    · exact ⟨hdegree, i, hu.symm ▸ same.1, same.2.1⟩

namespace MacaulayUpperShadowProofs

private abbrev otherVariables {σ : Type*} (i : σ) := {j : σ // j ≠ i}

private noncomputable abbrev liftFixedExponent {σ : Type*} [DecidableEq σ] (i : σ) (k : ℕ)
    (m : otherVariables i →₀ ℕ) : σ →₀ ℕ :=
  m.embDomain ⟨Subtype.val, Subtype.val_injective⟩ + Finsupp.single i k

private theorem liftFixedExponent_at {σ : Type*} [DecidableEq σ] (i : σ) (k : ℕ)
    (m : otherVariables i →₀ ℕ) : liftFixedExponent i k m i = k := by
  have hi : i ∉ Set.range (fun j : otherVariables i => j.val) := by
    rintro ⟨j, hj⟩
    exact j.property hj
  rw [liftFixedExponent, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.embDomain_of_notMem_range _ _ _ hi, zero_add]

private theorem liftFixedExponent_other {σ : Type*} [DecidableEq σ] {i : σ} (k : ℕ)
    (m : otherVariables i →₀ ℕ) (j : otherVariables i) :
    liftFixedExponent i k m j.val = m j := by
  rw [liftFixedExponent, Finsupp.add_apply, Finsupp.single_eq_of_ne j.property, add_zero]
  exact Finsupp.embDomain_apply_self ⟨Subtype.val, Subtype.val_injective⟩ m j

private theorem liftFixedExponent_degree {σ : Type*} [DecidableEq σ] (i : σ) (k : ℕ)
    (m : otherVariables i →₀ ℕ) : (liftFixedExponent i k m).degree = m.degree + k := by
  rw [liftFixedExponent, map_add, Finsupp.degree_single, Finsupp.embDomain_eq_mapDomain,
    Finsupp.degree_mapDomain]

private theorem liftFixedExponent_injective {σ : Type*} [DecidableEq σ] (i : σ) (k : ℕ) :
    Function.Injective (liftFixedExponent i k) := by
  intro a b h
  ext j
  rw [← liftFixedExponent_other k a j, ← liftFixedExponent_other k b j, h]

/-- Deleting a fixed coordinate identifies the degree-`d + k` fiber with
the degree-`d` slice on the other variables.
Source: Mermin, Compressed ideals, Notation 2.5, coordinate slices. -/
theorem fixedExponentDegreeFiber_aux {σ : Type*} [Fintype σ] [DecidableEq σ]
    (i : σ) (d k : ℕ) :
    let incl : {j : σ // j ≠ i} ↪ σ := ⟨Subtype.val, Subtype.val_injective⟩
    (monomialDegreeSlice σ (d + k)).filter (fun m => m i = k) =
      (monomialDegreeSlice {j : σ // j ≠ i} d).image
        (fun m => m.embDomain incl + Finsupp.single i k) := by
  change (monomialDegreeSlice σ (d + k)).filter (fun m => m i = k) =
    (monomialDegreeSlice (otherVariables i) d).image (liftFixedExponent i k)
  ext u
  simp only [Finset.mem_filter, Finset.mem_image, memDegreeSlice]
  constructor
  · rintro ⟨hdegree, hexp⟩
    let m := u.subtypeDomain (fun j => j ≠ i)
    have hlu : liftFixedExponent i k m = u := by
      ext j
      by_cases hj : j = i
      · subst j
        rw [liftFixedExponent_at, hexp]
      · exact liftFixedExponent_other k m ⟨j, hj⟩
    refine ⟨m, ?_, hlu⟩
    rw [← hlu, liftFixedExponent_degree] at hdegree
    exact Nat.add_right_cancel hdegree
  · rintro ⟨m, hdegree, rfl⟩
    exact ⟨by rw [liftFixedExponent_degree, hdegree], liftFixedExponent_at i k m⟩

private theorem memUpperShadow {τ : Type*} [Fintype τ] {n : ℕ}
    {B : Finset (τ →₀ ℕ)} {v : τ →₀ ℕ} :
    v ∈ monomialUpperShadow n B ↔
      v.degree = n + 1 ∧ ∃ j : τ, 1 ≤ v j ∧ v - Finsupp.single j 1 ∈ B := by
  classical
  simp only [monomialUpperShadow, Finset.mem_filter, memDegreeSlice]

/-- Within a fixed-exponent fiber, shadowing commutes with deleting the
fixed coordinate.
Source: Mermin, Compressed ideals, proof of Theorem 2.9, multiplication by a variable other than the fixed variable. -/
theorem fixedExponentUpperShadow_aux {σ : Type*} [Fintype σ] [DecidableEq σ]
    (i : σ) (d k : ℕ) (A : Finset ({j : σ // j ≠ i} →₀ ℕ)) :
    let incl : {j : σ // j ≠ i} ↪ σ := ⟨Subtype.val, Subtype.val_injective⟩
    let liftExponent : ({j : σ // j ≠ i} →₀ ℕ) → (σ →₀ ℕ) :=
      fun m => m.embDomain incl + Finsupp.single i k
    (monomialUpperShadow (d + k) (A.image liftExponent)).filter (fun m => m i = k) =
      (monomialUpperShadow d A).image liftExponent := by
  change (monomialUpperShadow (d + k) (A.image (liftFixedExponent i k))).filter
    (fun m => m i = k) = (monomialUpperShadow d A).image (liftFixedExponent i k)
  have hdelete (m : otherVariables i →₀ ℕ) (j : otherVariables i) :
      liftFixedExponent i k m - Finsupp.single j.val 1 =
        liftFixedExponent i k (m - Finsupp.single j 1) := by
    ext x
    by_cases hx : x = i
    · subst x
      rw [Finsupp.tsub_apply, liftFixedExponent_at,
        Finsupp.single_eq_of_ne (Ne.symm j.property), tsub_zero, liftFixedExponent_at]
    · let x' : otherVariables i := ⟨x, hx⟩
      rw [Finsupp.tsub_apply]
      change liftFixedExponent i k m x'.val - Finsupp.single j.val (1 : ℕ) x'.val =
        liftFixedExponent i k (m - Finsupp.single j 1) x'.val
      rw [liftFixedExponent_other, liftFixedExponent_other, Finsupp.tsub_apply]
      by_cases h : x' = j
      · rw [h, Finsupp.single_eq_same, Finsupp.single_eq_same]
      · have hval : x'.val ≠ j.val := fun he => h (Subtype.ext he)
        rw [Finsupp.single_eq_of_ne hval, Finsupp.single_eq_of_ne h]
  ext u
  constructor
  · intro hu
    obtain ⟨hshadow, hexp⟩ := Finset.mem_filter.mp hu
    obtain ⟨hdegree, other | same⟩ := (mem_upperShadow_fiber _ _ _ _ _ hexp).mp hshadow
    · obtain ⟨j, hji, hj, hpred⟩ := other
      have hsum : u.degree = d + 1 + k := by omega
      have hfiber : u ∈ (monomialDegreeSlice σ (d + 1 + k)).filter (fun v => v i = k) :=
        Finset.mem_filter.mpr ⟨memDegreeSlice.mpr hsum, hexp⟩
      rw [fixedExponentDegreeFiber_aux i (d + 1) k] at hfiber
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hfiber
      refine Finset.mem_image.mpr ⟨m, ?_, rfl⟩
      let j' : otherVariables i := ⟨j, hji⟩
      change 1 ≤ liftFixedExponent i k m j'.val at hj
      rw [liftFixedExponent_other] at hj
      have hp := (Finset.mem_filter.mp hpred).1
      change liftFixedExponent i k m - Finsupp.single j'.val 1 ∈ _ at hp
      rw [hdelete m j'] at hp
      obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp hp
      have hae := liftFixedExponent_injective i k heq
      have hpred' : m - Finsupp.single j' 1 ∈ A := hae ▸ ha
      exact (memUpperShadow (B := A) (v := m)).mpr ⟨memDegreeSlice.mp hm, j', hj, hpred'⟩
    · obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (Finset.mem_filter.mp same.2).1
      have hpredExp := (Finset.mem_filter.mp same.2).2
      rw [← ha, liftFixedExponent_at] at hpredExp
      omega
  · rintro hu
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hdegree, j, hj, hpred⟩ := memUpperShadow.mp hm
    refine Finset.mem_filter.mpr ⟨?_, liftFixedExponent_at i k m⟩
    refine memUpperShadow.mpr ⟨?_, j.val, ?_, ?_⟩
    · rw [liftFixedExponent_degree, hdegree]
      omega
    · rw [liftFixedExponent_other]
      exact hj
    · rw [hdelete m j]
      exact Finset.mem_image.mpr ⟨_, hpred, rfl⟩

/-- The shadow fiber is the union of its within-fiber shadow and the previous
fiber multiplied by the fixed variable.
Source: Mermin, Compressed ideals, proof of Theorem 2.9, multiplication by the fixed variable and by the other variables. -/
theorem fixedExponentShadowDecomposition_aux {σ : Type*} [Fintype σ] [DecidableEq σ]
    (d : ℕ) (A : Finset (σ →₀ ℕ)) (hA : A ⊆ monomialDegreeSlice σ d)
    (i : σ) (k : ℕ) :
    (monomialUpperShadow d A).filter (fun m => m i = k) =
      (monomialUpperShadow d (A.filter (fun m => m i = k))).filter (fun m => m i = k) ∪
        if 1 ≤ k then
          (A.filter (fun m => m i = k - 1)).image (fun m => m + Finsupp.single i 1)
        else ∅ := by
  ext u
  constructor
  · intro hu
    obtain ⟨hshadow, hexp⟩ := Finset.mem_filter.mp hu
    obtain ⟨hdegree, other | same⟩ := (mem_upperShadow_fiber d A i k u hexp).mp hshadow
    · obtain ⟨j, _, hj, hpred⟩ := other
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨memUpperShadow.mpr ⟨hdegree, j, hj, hpred⟩, hexp⟩)
    · obtain ⟨hk, hpred⟩ := same
      refine Finset.mem_union_right _ ?_
      rw [if_pos hk]
      have hi : 1 ≤ u i := hexp.symm ▸ hk
      exact Finset.mem_image.mpr
        ⟨_, hpred, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)⟩
  · intro hu
    rcases Finset.mem_union.mp hu with hwithin | hprevious
    · obtain ⟨hshadow, hexp⟩ := Finset.mem_filter.mp hwithin
      obtain ⟨hdegree, j, hj, hpred⟩ := memUpperShadow.mp hshadow
      exact Finset.mem_filter.mpr
        ⟨memUpperShadow.mpr ⟨hdegree, j, hj, (Finset.mem_filter.mp hpred).1⟩, hexp⟩
    · by_cases hk : 1 ≤ k
      · rw [if_pos hk] at hprevious
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hprevious
        obtain ⟨hmA, hmExp⟩ := Finset.mem_filter.mp hm
        have hmDeg := memDegreeSlice.mp (hA hmA)
        refine Finset.mem_filter.mpr ⟨memUpperShadow.mpr ⟨?_, i, ?_, ?_⟩, ?_⟩
        · rw [map_add, Finsupp.degree_single, hmDeg]
        · simp only [Finsupp.add_apply, Finsupp.single_eq_same]
          omega
        · rw [add_tsub_cancel_right]
          exact hmA
        · rw [Finsupp.add_apply, Finsupp.single_eq_same, hmExp, Nat.sub_add_cancel hk]
      · rw [if_neg hk] at hprevious
        exact (Finset.notMem_empty u hprevious).elim

-- In a common target fiber, the compressed contributions are nested after lifting.
private theorem card_lifted_terminal_union_le {σ : Type*} [Fintype σ] [DecidableEq σ]
    (i : σ) (k : ℕ)
    (e : otherVariables i ≃ Fin (Fintype.card (otherVariables i))) (d : ℕ)
    (P Q : Finset (otherVariables i →₀ ℕ)) (U V : Finset (σ →₀ ℕ))
    (hP : P ⊆ monomialDegreeSlice (otherVariables i) d)
    (hQ : Q ⊆ monomialDegreeSlice (otherVariables i) d)
    (htP : IsMonomialColexInitial e d (monomialDegreeSlice (otherVariables i) d \ P))
    (htQ : IsMonomialColexInitial e d (monomialDegreeSlice (otherVariables i) d \ Q))
    (hcP : P.card ≤ U.card) (hcQ : Q.card ≤ V.card) :
    ((P.image (liftFixedExponent i k)) ∪ (Q.image (liftFixedExponent i k))).card ≤
      (U ∪ V).card := by
  classical
  rcases le_total P.card Q.card with hPQ | hQP
  · have hsub := terminal_subset_of_card_le e d P Q hP hQ htP htQ hPQ
    rw [Finset.union_eq_right.mpr (Finset.image_subset_image hsub),
      Finset.card_image_of_injective Q (liftFixedExponent_injective i k)]
    exact hcQ.trans (Finset.card_le_card Finset.subset_union_right)
  · have hsub := terminal_subset_of_card_le e d Q P hQ hP htQ htP hQP
    rw [Finset.union_eq_left.mpr (Finset.image_subset_image hsub),
      Finset.card_image_of_injective P (liftFixedExponent_injective i k)]
    exact hcP.trans (Finset.card_le_card Finset.subset_union_left)

-- The per-exponent bounds sum to the full shadow bound.
private theorem card_upperShadow_le_of_fiberwise {σ : Type*} [Fintype σ] [DecidableEq σ]
    (i : σ) (d : ℕ) (A B : Finset (σ →₀ ℕ))
    (h : ∀ k : ℕ, ((monomialUpperShadow d A).filter (fun m => m i = k)).card ≤
      ((monomialUpperShadow d B).filter (fun m => m i = k)).card) :
    (monomialUpperShadow d A).card ≤ (monomialUpperShadow d B).card := by
  classical
  let S := monomialUpperShadow d A
  let T := monomialUpperShadow d B
  let exponents := (S ∪ T).image (fun m => m i)
  have hS : ∀ m ∈ S, m i ∈ exponents := fun m hm =>
    Finset.mem_image.mpr ⟨m, Finset.mem_union_left T hm, rfl⟩
  have hT : ∀ m ∈ T, m i ∈ exponents := fun m hm =>
    Finset.mem_image.mpr ⟨m, Finset.mem_union_right S hm, rfl⟩
  change S.card ≤ T.card
  rw [Finset.card_eq_sum_card_fiberwise hS, Finset.card_eq_sum_card_fiberwise hT]
  exact Finset.sum_le_sum (fun k _ => h k)

-- Restrict an arbitrary degree family, then recover the original fiber by lifting.
private theorem exists_restricted_fiber {σ : Type*} [Fintype σ] [DecidableEq σ]
    (i : σ) (d k : ℕ) (A : Finset (σ →₀ ℕ))
    (hA : A ⊆ monomialDegreeSlice σ (d + k)) :
    ∃ R : Finset (otherVariables i →₀ ℕ),
      R ⊆ monomialDegreeSlice (otherVariables i) d ∧
      R.image (liftFixedExponent i k) = A.filter (fun m => m i = k) := by
  classical
  let R := (monomialDegreeSlice (otherVariables i) d).filter
    (fun m => liftFixedExponent i k m ∈ A)
  refine ⟨R, Finset.filter_subset _ _, ?_⟩
  ext u
  constructor
  · intro hu
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).2, liftFixedExponent_at i k m⟩
  · intro hu
    obtain ⟨huA, hui⟩ := Finset.mem_filter.mp hu
    have hfiber : u ∈ (monomialDegreeSlice σ (d + k)).filter (fun m => m i = k) :=
      Finset.mem_filter.mpr ⟨hA huA, hui⟩
    rw [fixedExponentDegreeFiber_aux i d k] at hfiber
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hfiber
    exact Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨hm, huA⟩, rfl⟩

-- Taking the relative complement of a prefix produces a terminal family of any allowed size.
private theorem exists_terminal_card_eq {σ : Type*} [Fintype σ] [DecidableEq σ]
    (e : σ ≃ Fin (Fintype.card σ)) (d k : ℕ)
    (hk : k ≤ (monomialDegreeSlice σ d).card) :
    ∃ L : Finset (σ →₀ ℕ), L ⊆ monomialDegreeSlice σ d ∧ L.card = k ∧
      IsMonomialColexInitial e d (monomialDegreeSlice σ d \ L) := by
  let S := monomialDegreeSlice σ d
  obtain ⟨I, hcard, hdegree, hinitial⟩ :=
    exists_monomialColexInitial_card_eq_aux e d (S.card - k) (Nat.sub_le _ _)
  have hI : I ⊆ S := fun m hm => memDegreeSlice.mpr (hdegree m hm)
  refine ⟨S \ I, Finset.sdiff_subset, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset hI, hcard, Nat.sub_sub_self hk]
  · change IsMonomialColexInitial e d (S \ (S \ I))
    rwa [Finset.sdiff_sdiff_eq_self hI]

-- Assemble equal-cardinality terminal replacements over the occupied exponents.
private theorem exists_terminal_replacement {σ : Type*} [Fintype σ] [DecidableEq σ]
    (i : σ) (e : otherVariables i ≃ Fin (Fintype.card (otherVariables i)))
    (d : ℕ) (A : Finset (σ →₀ ℕ)) (hA : A ⊆ monomialDegreeSlice σ d) :
    ∃ B : Finset (σ →₀ ℕ), B ⊆ monomialDegreeSlice σ d ∧
      ∀ k : ℕ, ∃ L : Finset (otherVariables i →₀ ℕ),
        L ⊆ monomialDegreeSlice (otherVariables i) (d - k) ∧
        IsMonomialColexInitial e (d - k)
          (monomialDegreeSlice (otherVariables i) (d - k) \ L) ∧
        L.card = (A.filter (fun m => m i = k)).card ∧
        L.image (liftFixedExponent i k) = B.filter (fun m => m i = k) := by
  classical
  let E := A.image (fun m => m i)
  have hle (k : ℕ) (hk : k ∈ E) : k ≤ d := by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
    have hsingle : Finsupp.single i (m i) ≤ m := Finsupp.single_le_iff.mpr le_rfl
    have hdeg := Finsupp.degree_strictMono.monotone hsingle
    rw [Finsupp.degree_single, memDegreeSlice.mp (hA hm)] at hdeg
    exact hdeg
  have hex (k : ℕ) : ∃ L : Finset (otherVariables i →₀ ℕ),
      L ⊆ monomialDegreeSlice (otherVariables i) (d - k) ∧
      L.card = (A.filter (fun m => m i = k)).card ∧
      IsMonomialColexInitial e (d - k)
        (monomialDegreeSlice (otherVariables i) (d - k) \ L) := by
    apply exists_terminal_card_eq
    by_cases hk : k ∈ E
    · have hA' : A ⊆ monomialDegreeSlice σ (d - k + k) := by
        rwa [Nat.sub_add_cancel (hle k hk)]
      obtain ⟨R, hR, hRimage⟩ := exists_restricted_fiber i (d - k) k A hA'
      rw [← hRimage, Finset.card_image_of_injective R (liftFixedExponent_injective i k)]
      exact Finset.card_le_card hR
    · have hempty : A.filter (fun m => m i = k) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro m hm
        obtain ⟨hmA, hmi⟩ := Finset.mem_filter.mp hm
        exact hk (Finset.mem_image.mpr ⟨m, hmA, hmi⟩)
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
  choose L hL hcard hterminal using hex
  let B := E.biUnion (fun k => (L k).image (liftFixedExponent i k))
  have hB : B ⊆ monomialDegreeSlice σ d := by
    intro m hm
    obtain ⟨k, hk, hm⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hm
    apply memDegreeSlice.mpr
    rw [liftFixedExponent_degree, memDegreeSlice.mp (hL k hu), Nat.sub_add_cancel (hle k hk)]
  refine ⟨B, hB, fun k => ⟨L k, hL k, hterminal k, hcard k, ?_⟩⟩
  ext m
  constructor
  · intro hm
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hm
    have hk : k ∈ E := by
      by_contra hnot
      have hpos : 0 < (A.filter (fun m => m i = k)).card :=
        hcard k ▸ Finset.card_pos.mpr ⟨u, hu⟩
      obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
      obtain ⟨hvA, hvi⟩ := Finset.mem_filter.mp hv
      exact hnot (Finset.mem_image.mpr ⟨v, hvA, hvi⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨k, hk, hm⟩,
      liftFixedExponent_at i k u⟩
  · intro hm
    obtain ⟨hmB, hmi⟩ := Finset.mem_filter.mp hm
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hmB
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hj
    rw [liftFixedExponent_at] at hmi
    exact hmi ▸ hj

private theorem card_upperShadow_le_of_terminal_fibers {σ : Type*} [Fintype σ] [DecidableEq σ]
    (i : σ) (e : otherVariables i ≃ Fin (Fintype.card (otherVariables i)))
    (d : ℕ) (A B : Finset (σ →₀ ℕ)) (hA : A ⊆ monomialDegreeSlice σ d)
    (hB : B ⊆ monomialDegreeSlice σ d)
    (hmin : ∀ n (R L : Finset (otherVariables i →₀ ℕ)),
      R ⊆ monomialDegreeSlice (otherVariables i) n →
      L ⊆ monomialDegreeSlice (otherVariables i) n → L.card = R.card →
      IsMonomialColexInitial e n (monomialDegreeSlice (otherVariables i) n \ L) →
      (monomialUpperShadow n L).card ≤ (monomialUpperShadow n R).card)
    (hfibers : ∀ k : ℕ, ∃ L : Finset (otherVariables i →₀ ℕ),
      L ⊆ monomialDegreeSlice (otherVariables i) (d - k) ∧
      IsMonomialColexInitial e (d - k)
        (monomialDegreeSlice (otherVariables i) (d - k) \ L) ∧
      L.card = (A.filter (fun m => m i = k)).card ∧
      L.image (liftFixedExponent i k) = B.filter (fun m => m i = k)) :
    (monomialUpperShadow d B).card ≤ (monomialUpperShadow d A).card := by
  classical
  choose L hL ht hc himage using hfibers
  have hshift (j : ℕ) :
      ((B.filter (fun m => m i = j)).image (fun m => m + Finsupp.single i 1)) =
        (L j).image (liftFixedExponent i (j + 1)) := by
    rw [← himage j, Finset.image_image]
    congr 1
    funext m
    change (_ + Finsupp.single i j) + Finsupp.single i 1 =
      _ + Finsupp.single i (j + 1)
    rw [add_assoc, Finsupp.single_add]
  have hshiftCard (j : ℕ) :
      ((L j).image (liftFixedExponent i (j + 1))).card =
        ((A.filter (fun m => m i = j)).image (fun m => m + Finsupp.single i 1)).card := by
    rw [Finset.card_image_of_injective _ (liftFixedExponent_injective i (j + 1)),
      hc j, Finset.card_image_of_injective _ (fun _ _ h => add_right_cancel h)]
  apply card_upperShadow_le_of_fiberwise i
  intro k
  rw [fixedExponentShadowDecomposition_aux d B hB, fixedExponentShadowDecomposition_aux d A hA]
  by_cases hk : k ≤ d
  · have hd := Nat.sub_add_cancel hk
    have hA' : A ⊆ monomialDegreeSlice σ (d - k + k) := hd.symm ▸ hA
    obtain ⟨R, hR, hRimage⟩ := exists_restricted_fiber i (d - k) k A hA'
    have hcard : (L k).card = R.card := by
      rw [hc k, ← hRimage, Finset.card_image_of_injective _ (liftFixedExponent_injective i k)]
    have transport (T : Finset (otherVariables i →₀ ℕ)) :
        (monomialUpperShadow d (T.image (liftFixedExponent i k))).filter (fun m => m i = k) =
          (monomialUpperShadow (d - k) T).image (liftFixedExponent i k) := by
      have h := fixedExponentUpperShadow_aux i (d - k) k T
      rwa [hd] at h
    rw [← himage k, ← hRimage, transport, transport]
    have hbound : (monomialUpperShadow (d - k) (L k)).card ≤
        ((monomialUpperShadow (d - k) R).image (liftFixedExponent i k)).card := by
      rw [Finset.card_image_of_injective _ (liftFixedExponent_injective i k)]
      exact hmin _ R (L k) hR (hL k) hcard (ht k)
    cases k with
    | zero =>
      have hzero : ¬ 1 ≤ (0 : ℕ) := by omega
      simp only [if_neg hzero, Finset.union_empty,
        Finset.card_image_of_injective _ (liftFixedExponent_injective i 0)] at hbound ⊢
      exact hbound
    | succ j =>
      simp only [if_pos (Nat.succ_pos j), Nat.succ_sub_one, hshift j]
      have hdegree : d - j = d - (j + 1) + 1 := by omega
      apply card_lifted_terminal_union_le i _ e
      · exact fun _ hm => memDegreeSlice.mpr (memUpperShadow.mp hm).1
      · rw [← hdegree]
        exact hL j
      · exact upperShadow_terminal e _ _ (ht (j + 1))
      · rw [← hdegree]
        exact ht j
      · exact hbound
      · have hcardPrevious :
            (L j).card =
              ((A.filter (fun m => m i = j)).image (fun m => m + Finsupp.single i 1)).card :=
          (Finset.card_image_of_injective _ (liftFixedExponent_injective i (j + 1))).symm.trans
            (hshiftCard j)
        exact hcardPrevious.le
  · have emptyWithin (C : Finset (σ →₀ ℕ)) (hC : C ⊆ monomialDegreeSlice σ d) :
        (monomialUpperShadow d (C.filter (fun m => m i = k))).filter (fun m => m i = k) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro m hm
      obtain ⟨_, j, _, hj⟩ := memUpperShadow.mp (Finset.mem_filter.mp hm).1
      obtain ⟨hp, hpk⟩ := Finset.mem_filter.mp hj
      have hs : Finsupp.single i ((m - Finsupp.single j (1 : ℕ) : σ →₀ ℕ) i) ≤ m - Finsupp.single j 1 :=
        Finsupp.single_le_iff.mpr le_rfl
      have hdeg := Finsupp.degree_strictMono.monotone hs
      rw [Finsupp.degree_single, hpk, memDegreeSlice.mp (hC hp)] at hdeg
      exact hk hdeg
    rw [emptyWithin A hA, emptyWithin B hB, Finset.empty_union, Finset.empty_union]
    cases k with
    | zero => exact (hk (Nat.zero_le d)).elim
    | succ j =>
      simp only [if_pos (Nat.succ_pos j), Nat.succ_sub_one]
      exact ((congrArg Finset.card (hshift j)).trans (hshiftCard j)).le

-- Equal fiber sizes give equal total size even when the occupied exponents differ.
private theorem card_eq_of_equal_exponent_fibers {σ : Type*} [DecidableEq σ]
    (i : σ) (A B : Finset (σ →₀ ℕ))
    (h : ∀ k : ℕ, (A.filter (fun m => m i = k)).card =
      (B.filter (fun m => m i = k)).card) : A.card = B.card := by
  classical
  let exponents := (A ∪ B).image (fun m => m i)
  have hA : ∀ m ∈ A, m i ∈ exponents := fun m hm =>
    Finset.mem_image.mpr ⟨m, Finset.mem_union_left B hm, rfl⟩
  have hB : ∀ m ∈ B, m i ∈ exponents := fun m hm =>
    Finset.mem_image.mpr ⟨m, Finset.mem_union_right A hm, rfl⟩
  rw [Finset.card_eq_sum_card_fiberwise hA, Finset.card_eq_sum_card_fiberwise hB]
  exact Finset.sum_congr rfl (fun k _ => h k)

-- Lift terminality to comparisons between monomials agreeing at the fixed coordinate.
private theorem mem_of_terminal_exponent_fiber {σ : Type*} [Fintype σ] [DecidableEq σ]
    (i : σ) (e : σ ≃ Fin (Fintype.card σ))
    (r : otherVariables i ≃ Fin (Fintype.card (otherVariables i)))
    (hr : ∀ j t : otherVariables i, r j < r t ↔ e j.val < e t.val)
    (d : ℕ) (B : Finset (σ →₀ ℕ)) (hB : B ⊆ monomialDegreeSlice σ d)
    (hf : ∀ k : ℕ, ∃ L : Finset (otherVariables i →₀ ℕ),
      IsMonomialColexInitial r (d - k) (monomialDegreeSlice (otherVariables i) (d - k) \ L) ∧
      L.image (liftFixedExponent i k) = B.filter (fun m => m i = k))
    {u v : σ →₀ ℕ} (hu : u ∈ B) (hv : v ∈ monomialDegreeSlice σ d)
    (hfixed : v i = u i)
    (hlt : ∃ j : σ, u j < v j ∧ ∀ t, e j < e t → u t = v t) : v ∈ B := by
  classical
  let k := u i
  have hk : k ≤ d := by
    have hs : Finsupp.single i k ≤ u := Finsupp.single_le_iff.mpr le_rfl
    have hb := Finsupp.degree_strictMono.monotone hs
    rwa [Finsupp.degree_single, memDegreeSlice.mp (hB hu)] at hb
  obtain ⟨L, hL, himage⟩ := hf k
  have huImage : u ∈ L.image (liftFixedExponent i k) := by
    rw [himage]
    exact Finset.mem_filter.mpr ⟨hu, rfl⟩
  obtain ⟨a, ha, hau⟩ := Finset.mem_image.mp huImage
  have hvFiber : v ∈ (monomialDegreeSlice σ (d - k + k)).filter (fun m => m i = k) := by
    rw [Nat.sub_add_cancel hk]
    exact Finset.mem_filter.mpr ⟨hv, hfixed⟩
  rw [fixedExponentDegreeFiber_aux i (d - k) k] at hvFiber
  obtain ⟨b, hb, hbv⟩ := Finset.mem_image.mp hvFiber
  change liftFixedExponent i k b = v at hbv
  have haDegree : a.degree = d - k := by
    have h := memDegreeSlice.mp (hB hu)
    rw [← hau, liftFixedExponent_degree] at h
    exact Nat.add_right_cancel (h.trans (Nat.sub_add_cancel hk).symm)
  by_contra hvB
  have hbL : b ∉ L := by
    intro hbL
    apply hvB
    have h : v ∈ L.image (liftFixedExponent i k) := Finset.mem_image.mpr ⟨b, hbL, hbv⟩
    rw [himage] at h
    exact (Finset.mem_filter.mp h).1
  obtain ⟨j, hj, hagree⟩ := hlt
  have hji : j ≠ i := by
    intro h
    subst j
    exact (ne_of_lt hj) hfixed.symm
  have hcmp : ∃ j : otherVariables i, a j < b j ∧
      ∀ t, r j < r t → a t = b t := by
    refine ⟨⟨j, hji⟩, ?_, fun t ht => ?_⟩
    · simpa only [← hau, ← hbv, liftFixedExponent_other k a ⟨j, hji⟩,
        liftFixedExponent_other k b ⟨j, hji⟩] using hj
    · simpa only [← hau, ← hbv, liftFixedExponent_other k a t,
        liftFixedExponent_other k b t] using hagree t.val ((hr ⟨j, hji⟩ t).mp ht)
  exact (Finset.mem_sdiff.mp (hL b (Finset.mem_sdiff.mpr ⟨hb, hbL⟩)
    a haDegree hcmp)).2 ha

-- The restricted indexing preserves the ambient order of the remaining variables.
private theorem exists_restricted_indexing {σ : Type*} [Fintype σ] [DecidableEq σ]
    (i : σ) (e : σ ≃ Fin (Fintype.card σ)) :
    ∃ r : otherVariables i ≃ Fin (Fintype.card (otherVariables i)),
      ∀ j t : otherVariables i, r j < r t ↔ e j.val < e t.val := by
  let key (j : otherVariables i) := e j.val
  letI : LinearOrder (otherVariables i) :=
    LinearOrder.lift' key (e.injective.comp Subtype.val_injective)
  let order := (Fintype.orderIsoFinOfCardEq (otherVariables i) rfl).symm
  exact ⟨order.toEquiv, fun _ _ => order.lt_iff_lt⟩

-- Rank the ambient degree slice for the termination argument.
private theorem exists_strict_colex_rank {σ : Type*} [Fintype σ]
    (e : σ ≃ Fin (Fintype.card σ)) (d : ℕ) :
    ∃ rank : (σ →₀ ℕ) → ℕ,
      ∀ u ∈ monomialDegreeSlice σ d, ∀ v ∈ monomialDegreeSlice σ d,
        (∃ j, u j < v j ∧ ∀ t, e j < e t → u t = v t) → rank u < rank v := by
  classical
  let slice := monomialDegreeSlice σ d
  let key (m : σ →₀ ℕ) : Colex (Fin (Fintype.card σ) → ℕ) :=
    toColex (fun j => m (e.symm j))
  let keys := slice.image key
  let order := (Fintype.orderIsoFinOfCardEq ↥keys rfl).symm
  let rankedKey (m : σ →₀ ℕ) (hm : m ∈ slice) : ↥keys :=
    ⟨key m, Finset.mem_image_of_mem key hm⟩
  let rank (m : σ →₀ ℕ) : ℕ := if hm : m ∈ slice then (order (rankedKey m hm)).val else 0
  refine ⟨rank, fun u hu v hv hlt => ?_⟩
  change u ∈ slice at hu
  change v ∈ slice at hv
  simp only [rank, dif_pos hu, dif_pos hv]
  change order (rankedKey u hu) < order (rankedKey v hv)
  apply order.strictMono
  obtain ⟨j, hj, hagree⟩ := hlt
  change Pi.Lex (· > ·) (· < ·) (ofColex (key u)) (ofColex (key v))
  refine ⟨e j, fun t ht => ?_, ?_⟩
  · exact hagree (e.symm t) (by simpa only [Equiv.apply_symm_apply] using ht)
  · simpa only [key, ofColex_toColex, Equiv.symm_apply_apply] using hj

-- A family maximizing colex among shadow-bounded families is stable under every
-- size-preserving terminal replacement whose shadow does not grow.
private theorem exists_stable_shadow_family {σ : Type*} [Fintype σ] [DecidableEq σ]
    (e : σ ≃ Fin (Fintype.card σ)) (d : ℕ)
    (A : Finset (σ →₀ ℕ)) (hA : A ⊆ monomialDegreeSlice σ d)
    (hmin : ∀ (i : σ) (r : otherVariables i ≃ Fin (Fintype.card (otherVariables i)))
      n (R L : Finset (otherVariables i →₀ ℕ)),
      R ⊆ monomialDegreeSlice (otherVariables i) n →
      L ⊆ monomialDegreeSlice (otherVariables i) n → L.card = R.card →
      IsMonomialColexInitial r n (monomialDegreeSlice (otherVariables i) n \ L) →
      (monomialUpperShadow n L).card ≤ (monomialUpperShadow n R).card) :
    ∃ B : Finset (σ →₀ ℕ), B ⊆ monomialDegreeSlice σ d ∧
      B.card = A.card ∧ (monomialUpperShadow d B).card ≤ (monomialUpperShadow d A).card ∧
      ∀ (i : σ) {u v : σ →₀ ℕ}, u ∈ B → v ∈ monomialDegreeSlice σ d → v i = u i →
        (∃ j : σ, u j < v j ∧ ∀ t, e j < e t → u t = v t) → v ∈ B := by
  classical
  let key (m : σ →₀ ℕ) : Colex (Fin (Fintype.card σ) → ℕ) :=
    toColex (fun j => m (e.symm j))
  have keyInjective : Function.Injective key := by
    intro u v huv
    ext i
    have h := congrArg (fun f : Colex (Fin (Fintype.card σ) → ℕ) => ofColex f (e i)) huv
    simpa only [key, ofColex_toColex, Equiv.symm_apply_apply] using h
  have compare (u v : σ →₀ ℕ) :
      key u < key v ↔ ∃ j : σ, u j < v j ∧ ∀ t, e j < e t → u t = v t := by
    change Pi.Lex (· > ·) (· < ·) (ofColex (key u)) (ofColex (key v)) ↔ _
    constructor
    · rintro ⟨j, hagree, hj⟩
      refine ⟨e.symm j, hj, fun t ht => ?_⟩
      have h := hagree (e t) (by simpa only [Equiv.apply_symm_apply] using ht)
      simpa only [key, ofColex_toColex, Equiv.symm_apply_apply] using h
    · rintro ⟨j, hj, hagree⟩
      refine ⟨e j, fun t ht => ?_, ?_⟩
      · exact hagree (e.symm t) (by simpa only [Equiv.apply_symm_apply] using ht)
      · simpa only [key, ofColex_toColex, Equiv.symm_apply_apply] using hj
  let bound := (monomialUpperShadow d A).card
  let families := (monomialDegreeSlice σ d).powerset.filter
    (fun C => C.card = A.card ∧ (monomialUpperShadow d C).card ≤ bound)
  have hmem {C : Finset (σ →₀ ℕ)} :
      C ∈ families ↔ C ⊆ monomialDegreeSlice σ d ∧
        C.card = A.card ∧ (monomialUpperShadow d C).card ≤ bound := by
    rw [Finset.mem_filter, Finset.mem_powerset]
  let score (C : Finset (σ →₀ ℕ)) := toColex (C.image key)
  obtain ⟨B, hB, hmax⟩ := Finset.exists_max_image families score
    ⟨A, hmem.mpr ⟨hA, rfl, le_rfl⟩⟩
  obtain ⟨hBslice, hBcard, hBshadow⟩ := hmem.mp hB
  refine ⟨B, hBslice, hBcard, hBshadow, fun i => ?_⟩
  obtain ⟨r, hr⟩ := exists_restricted_indexing i e
  obtain ⟨C, hCslice, hCfibers⟩ := exists_terminal_replacement i r d B hBslice
  have hterminal (k : ℕ) : ∃ L : Finset (otherVariables i →₀ ℕ),
      IsMonomialColexInitial r (d - k) (monomialDegreeSlice (otherVariables i) (d - k) \ L) ∧
      L.image (liftFixedExponent i k) = C.filter (fun m => m i = k) := by
    obtain ⟨L, _, ht, _, himage⟩ := hCfibers k
    exact Exists.intro L (And.intro ht himage)
  have hup (u v : σ →₀ ℕ) (hu : u ∈ C) (hv : v ∈ monomialDegreeSlice σ d)
      (hfixed : v i = u i) (hlt : key u < key v) : v ∈ C :=
    mem_of_terminal_exponent_fiber i e r hr d C hCslice hterminal hu hv hfixed
      ((compare u v).mp hlt)
  have hcards (k : ℕ) :
      (B.filter (fun m => m i = k)).card = (C.filter (fun m => m i = k)).card := by
    obtain ⟨L, _, _, hc, himage⟩ := hCfibers k
    rw [← himage, Finset.card_image_of_injective _ (liftFixedExponent_injective i k), hc]
  have hCcard := card_eq_of_equal_exponent_fibers i B C hcards
  have hCshadow :=
    card_upperShadow_le_of_terminal_fibers i r d B C hBslice hCslice (hmin i r) hCfibers
  have heq : C = B := by
    by_contra hne
    have hbetter (b : σ →₀ ℕ) (hb : b ∈ B) (hbc : b ∉ C) :
        ∃ a ∈ C \ B, key b < key a := by
      let BF := B.filter (fun m => m i = b i)
      let CF := C.filter (fun m => m i = b i)
      have hnot : ¬ CF ⊆ BF := by
        intro hs
        have hsub := Finset.eq_of_subset_of_card_le hs (hcards (b i)).le
        have hbF : b ∈ BF := Finset.mem_filter.mpr ⟨hb, rfl⟩
        rw [← hsub] at hbF
        exact hbc (Finset.mem_filter.mp hbF).1
      obtain ⟨a, ha, haF⟩ := Finset.not_subset.mp hnot
      obtain ⟨haC, hai⟩ := Finset.mem_filter.mp ha
      have haB : a ∉ B := fun hab => haF (Finset.mem_filter.mpr ⟨hab, hai⟩)
      refine ⟨a, Finset.mem_sdiff.mpr ⟨haC, haB⟩, ?_⟩
      rcases lt_trichotomy (key b) (key a) with hlt | he | hgt
      · exact hlt
      · exact (haB (keyInjective he ▸ hb)).elim
      · exact (hbc (hup a b haC (hBslice hb) hai.symm hgt)).elim
    have hnonempty : (C \ B).Nonempty := by
      by_contra hn
      apply hne
      apply Finset.eq_of_subset_of_card_le _ hCcard.le
      intro a ha
      by_contra hab
      exact hn ⟨a, Finset.mem_sdiff.mpr ⟨ha, hab⟩⟩
    obtain ⟨a, ha, hamax⟩ := Finset.exists_max_image (C \ B) key hnonempty
    obtain ⟨haC, haB⟩ := Finset.mem_sdiff.mp ha
    have key_mem (D : Finset (σ →₀ ℕ)) (z : σ →₀ ℕ) : key z ∈ D.image key ↔ z ∈ D := by
      constructor
      · intro hz
        obtain ⟨w, hw, he⟩ := Finset.mem_image.mp hz
        exact keyInjective he ▸ hw
      · exact Finset.mem_image_of_mem key
    have hlt : score B < score C := by
      change toColex (B.image key) < toColex (C.image key)
      apply Finset.Colex.toColex_lt_toColex_iff_exists_forall_lt.mpr
      refine ⟨key a, (key_mem C a).mpr haC, fun h => haB ((key_mem B a).mp h), ?_⟩
      intro b hb hbc
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨v, hv, huv⟩ := hbetter u hu (fun h => hbc ((key_mem C u).mpr h))
      exact huv.trans_le (hamax v hv)
    exact (not_lt_of_ge (hmax C (hmem.mpr
      ⟨hCslice, hCcard.symm.trans hBcard, hCshadow.trans hBshadow⟩))) hlt
  intro u v hu hv hfixed hlt
  rw [← heq] at hu ⊢
  exact hup u v hu hv hfixed ((compare u v).mpr hlt)

-- A transfer to a higher-priority variable preserves a fiber whenever
-- there is a third variable. This gives strong stability of the family.
private theorem mem_transfer_of_stable_fibers {σ : Type*} [Fintype σ] [DecidableEq σ]
    (e : σ ≃ Fin (Fintype.card σ)) (d : ℕ) (B : Finset (σ →₀ ℕ))
    (hB : B ⊆ monomialDegreeSlice σ d)
    (hstable : ∀ (i : σ) {u v : σ →₀ ℕ}, u ∈ B → v ∈ monomialDegreeSlice σ d →
      v i = u i → (∃ j : σ, u j < v j ∧ ∀ t, e j < e t → u t = v t) → v ∈ B)
    {i j k : σ} (hki : k ≠ i) (hkj : k ≠ j) (hij : e i < e j)
    {m : σ →₀ ℕ} (hm : m ∈ B) (hi : 1 ≤ m i) :
    m - Finsupp.single i 1 + Finsupp.single j 1 ∈ B := by
  let v := m - Finsupp.single i 1 + Finsupp.single j 1
  have him : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr hi
  have hdeg := congrArg (fun f : σ →₀ ℕ => f.degree) (tsub_add_cancel_of_le him)
  rw [map_add, Finsupp.degree_single, memDegreeSlice.mp (hB hm)] at hdeg
  have hji : j ≠ i := fun h => (ne_of_lt hij) (congrArg e h.symm)
  apply hstable k hm (v := v)
  · apply memDegreeSlice.mpr
    simpa only [v, map_add, Finsupp.degree_single] using hdeg
  · simp only [v, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hki,
      Finsupp.single_eq_of_ne hkj, tsub_zero, add_zero]
  · refine ⟨j, ?_, fun t ht => ?_⟩
    · simp only [v, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hji,
        Finsupp.single_eq_same, tsub_zero, Nat.lt_succ_self]
    · have hti : t ≠ i := fun h => (ne_of_lt (hij.trans ht)) (congrArg e h.symm)
      have htj : t ≠ j := fun h => (ne_of_lt ht) (congrArg e h.symm)
      simp only [v, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hti,
        Finsupp.single_eq_of_ne htj, tsub_zero, add_zero]

-- For a strongly stable family, deleting the least-priority variable in
-- the support of a shadow monomial always returns a member.
private theorem least_predecessor_mem_of_transfer {σ : Type*} [Fintype σ] [DecidableEq σ]
    (e : σ ≃ Fin (Fintype.card σ)) (d : ℕ) (B : Finset (σ →₀ ℕ))
    (htransfer : ∀ {i j : σ} {m : σ →₀ ℕ}, e i < e j → m ∈ B → 1 ≤ m i →
      m - Finsupp.single i 1 + Finsupp.single j 1 ∈ B)
    {u : σ →₀ ℕ} (hu : u ∈ monomialUpperShadow d B)
    {i : σ} (hi : 1 ≤ u i) (hmin : ∀ t, 1 ≤ u t → e i ≤ e t) :
    u - Finsupp.single i 1 ∈ B := by
  obtain ⟨_, j, hj, hm⟩ := memUpperShadow.mp hu
  by_cases he : i = j
  · exact he.symm ▸ hm
  · have hlt : e i < e j := lt_of_le_of_ne (hmin j hj) (fun h => he (e.injective h))
    have hip : 1 ≤ (u - Finsupp.single j 1 : σ →₀ ℕ) i := by
      simpa only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne he, tsub_zero] using hi
    have hp := htransfer hlt hm hip
    have heq : u - Finsupp.single j 1 - Finsupp.single i 1 + Finsupp.single j 1 =
        u - Finsupp.single i 1 := by
      ext t
      simp only [Finsupp.add_apply, Finsupp.tsub_apply]
      by_cases ht : t = j
      · subst t
        simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Ne.symm he), tsub_zero]
        exact Nat.sub_add_cancel hj
      · simp only [Finsupp.single_eq_of_ne ht, tsub_zero, add_zero]
    rwa [heq] at hp

-- Count each shadow monomial by its predecessor at the least occupied variable.
private theorem card_upperShadow_eq_card_admissible_pairs {σ : Type*} [Fintype σ]
    [DecidableEq σ] (e : σ ≃ Fin (Fintype.card σ)) (d : ℕ) (B : Finset (σ →₀ ℕ))
    (hB : B ⊆ monomialDegreeSlice σ d)
    (htransfer : ∀ {i j : σ} {m : σ →₀ ℕ}, e i < e j → m ∈ B → 1 ≤ m i →
      m - Finsupp.single i 1 + Finsupp.single j 1 ∈ B) :
    (monomialUpperShadow d B).card =
      ((B ×ˢ Finset.univ).filter (fun p : (σ →₀ ℕ) × σ =>
        ∀ t, 1 ≤ p.1 t → e p.2 ≤ e t)).card := by
  classical
  let addVar (p : (σ →₀ ℕ) × σ) := p.1 + Finsupp.single p.2 1
  have positive (p : (σ →₀ ℕ) × σ) : 1 ≤ addVar p p.2 := by
    simp only [addVar, Finsupp.add_apply, Finsupp.single_eq_same]
    omega
  have least (p : (σ →₀ ℕ) × σ) (hp : ∀ t, 1 ≤ p.1 t → e p.2 ≤ e t)
      (t : σ) (ht : 1 ≤ addVar p t) : e p.2 ≤ e t := by
    by_cases he : t = p.2
    · rw [he]
    · apply hp t
      simpa only [addVar, Finsupp.add_apply, Finsupp.single_eq_of_ne he, add_zero] using ht
  have recover (p : (σ →₀ ℕ) × σ) : addVar p - Finsupp.single p.2 1 = p.1 := by
    exact add_tsub_cancel_right _ _
  symm
  apply Finset.card_bij (fun p _ => addVar p)
  · intro p hp
    have hm := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    apply memUpperShadow.mpr
    refine ⟨?_, p.2, positive p, ?_⟩
    · rw [show addVar p = p.1 + Finsupp.single p.2 1 from rfl, map_add,
        Finsupp.degree_single, memDegreeSlice.mp (hB hm)]
    · rwa [recover]
  · intro p hp q hq he
    have hpq := least p (Finset.mem_filter.mp hp).2 q.2 (he.symm ▸ positive q)
    have hqp := least q (Finset.mem_filter.mp hq).2 p.2 (he ▸ positive p)
    have hs := e.injective (le_antisymm hpq hqp)
    apply Prod.ext _ hs
    rw [← recover p, ← recover q, he, hs]
  · intro u hu
    obtain ⟨_, j, hj, _⟩ := memUpperShadow.mp hu
    obtain ⟨i, hi, hmin⟩ :=
      Finset.exists_min_image (Finset.univ.filter (fun t : σ => 1 ≤ u t)) e
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    have hip := (Finset.mem_filter.mp hi).2
    have hleast (t : σ) (ht : 1 ≤ u t) : e i ≤ e t :=
      hmin t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩)
    let m := u - Finsupp.single i 1
    have hm := least_predecessor_mem_of_transfer e d B htransfer hu hip hleast
    refine ⟨(m, i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨hm, Finset.mem_univ i⟩, ?_⟩, ?_⟩
    · intro t ht
      exact hleast t (ht.trans ((show m ≤ u from tsub_le_self) t))
    · exact tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hip)

-- Group admissible insertions by the variable that was inserted.
private theorem card_upperShadow_eq_sum_supported {σ : Type*} [Fintype σ] [DecidableEq σ]
    (e : σ ≃ Fin (Fintype.card σ)) (d : ℕ) (B : Finset (σ →₀ ℕ))
    (hB : B ⊆ monomialDegreeSlice σ d)
    (htransfer : ∀ {i j : σ} {m : σ →₀ ℕ}, e i < e j → m ∈ B → 1 ≤ m i →
      m - Finsupp.single i 1 + Finsupp.single j 1 ∈ B) :
    (monomialUpperShadow d B).card =
      ∑ i : σ, (B.filter (fun m => ∀ t, 1 ≤ m t → e i ≤ e t)).card := by
  classical
  rw [card_upperShadow_eq_card_admissible_pairs e d B hB htransfer]
  rw [Finset.card_eq_sum_card_fiberwise
    (fun p _ => Finset.mem_univ p.2)]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.card_bij (fun p _ => p.1)
  · intro p hp
    obtain ⟨hp, hpi⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp, hpLeast⟩ := Finset.mem_filter.mp hp
    have hpi' : p.2 = i := hpi
    refine Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hp).1, ?_⟩
    intro t ht
    rw [← hpi']
    exact hpLeast t ht
  · intro p hp q hq he
    exact Prod.ext he ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)
  · intro m hm
    obtain ⟨hm, hmLeast⟩ := Finset.mem_filter.mp hm
    exact ⟨(m, i), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hm, Finset.mem_univ i⟩, hmLeast⟩, rfl⟩, rfl⟩

-- An inversion in a fiber-stable family can only omit a monomial
-- involving the least variable when there are at least three variables.
private theorem least_exponent_pos_of_stable_inversion {σ : Type*} [Fintype σ]
    [DecidableEq σ] (e : σ ≃ Fin (Fintype.card σ)) (d : ℕ)
    (B : Finset (σ →₀ ℕ)) (hB : B ⊆ monomialDegreeSlice σ d)
    (hstable : ∀ (i : σ) {u v : σ →₀ ℕ}, u ∈ B → v ∈ monomialDegreeSlice σ d →
      v i = u i → (∃ j : σ, u j < v j ∧ ∀ t, e j < e t → u t = v t) → v ∈ B)
    {z s t : σ} (hzs : e z < e s) (hst : e s < e t)
    {u v : σ →₀ ℕ} (hu : u ∈ B) (hv : v ∈ monomialDegreeSlice σ d) (hvB : v ∉ B)
    (hlt : ∃ j : σ, u j < v j ∧ ∀ k, e j < e k → u k = v k) :
    0 < v z := by
  by_contra hn
  have hvz : v z = 0 := Nat.eq_zero_of_not_pos hn
  obtain ⟨j, hj, hagree⟩ := hlt
  by_cases hjs : e j ≤ e s
  · exact hvB (hstable t hu hv (hagree t (hjs.trans_lt hst)).symm ⟨j, hj, hagree⟩)
  · have hsj : e s < e j := lt_of_not_ge hjs
    have hzs' : z ≠ s := fun he => (ne_of_lt hzs) (congrArg e he)
    let w := u - Finsupp.single z (u z) + Finsupp.single s (u z)
    have hsub : Finsupp.single z (u z) ≤ u := Finsupp.single_le_iff.mpr le_rfl
    have hdeg := congrArg (fun f : σ →₀ ℕ => f.degree) (tsub_add_cancel_of_le hsub)
    rw [map_add, Finsupp.degree_single, memDegreeSlice.mp (hB hu)] at hdeg
    have hw : w ∈ monomialDegreeSlice σ d := by
      apply memDegreeSlice.mpr
      simpa only [w, map_add, Finsupp.degree_single] using hdeg
    have hwz : w z = 0 := by
      simp only [w, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hzs', Nat.sub_self, add_zero]
    have hw_eq (k : σ) (hk : e s < e k) : w k = u k := by
      have hkz : k ≠ z := fun he => (ne_of_lt (hzs.trans hk)) (congrArg e he.symm)
      have hks : k ≠ s := fun he => (ne_of_lt hk) (congrArg e he.symm)
      simp only [w, Finsupp.add_apply, Finsupp.tsub_apply,
        Finsupp.single_eq_of_ne hkz, Finsupp.single_eq_of_ne hks, tsub_zero, add_zero]
    have hwB : w ∈ B := by
      by_cases huz : u z = 0
      · simpa only [w, huz, Finsupp.single_zero, tsub_zero, add_zero] using hu
      · apply hstable t hu hw (hw_eq t hst)
        refine ⟨s, ?_, fun k hk => (hw_eq k hk).symm⟩
        simp only [w, Finsupp.add_apply, Finsupp.tsub_apply,
          Finsupp.single_eq_of_ne hzs'.symm, Finsupp.single_eq_same, tsub_zero]
        omega
    exact hvB (hstable z hwB hv (hvz.trans hwz.symm)
      ⟨j, (hw_eq j hsj).symm ▸ hj, fun k hk => (hw_eq k (hsj.trans hk)).trans (hagree k hk)⟩)

-- Terminality compares every member with every omission in the slice.
private theorem colex_lt_of_omitted_above {σ : Type*} [Fintype σ] [DecidableEq σ]
    (e : σ ≃ Fin (Fintype.card σ)) (d : ℕ) (L : Finset (σ →₀ ℕ))
    (hL : L ⊆ monomialDegreeSlice σ d)
    (hterminal : IsMonomialColexInitial e d (monomialDegreeSlice σ d \ L))
    {u v : σ →₀ ℕ} (hu : u ∈ monomialDegreeSlice σ d) (huL : u ∉ L) (hv : v ∈ L) :
    ∃ j : σ, u j < v j ∧ ∀ t, e j < e t → u t = v t := by
  let key (m : σ →₀ ℕ) : Colex (Fin (Fintype.card σ) → ℕ) :=
    toColex (fun j => m (e.symm j))
  have compare {a b : σ →₀ ℕ} (h : key a < key b) :
      ∃ j : σ, a j < b j ∧ ∀ t, e j < e t → a t = b t := by
    change Pi.Lex (· > ·) (· < ·) (ofColex (key a)) (ofColex (key b)) at h
    obtain ⟨j, hagree, hj⟩ := h
    refine ⟨e.symm j, hj, fun t ht => ?_⟩
    have ht' : j < e t := by simpa only [Equiv.apply_symm_apply] using ht
    simpa only [key, ofColex_toColex, Equiv.symm_apply_apply] using hagree (e t) ht'
  rcases lt_trichotomy (key u) (key v) with h | h | h
  · exact compare h
  · have heq : u = v := by
      ext i
      have hi := congrArg (fun f : Colex (Fin (Fintype.card σ) → ℕ) => ofColex f (e i)) h
      simpa only [key, ofColex_toColex, Equiv.symm_apply_apply] using hi
    exact (huL (heq.symm ▸ hv)).elim
  · exact ((Finset.mem_sdiff.mp
      (hterminal u (Finset.mem_sdiff.mpr ⟨hu, huL⟩)
        v (memDegreeSlice.mp (hL hv)) (compare h))).2 hv).elim

-- The least-variable summand is the whole family. In every other summand,
-- an extra member of the terminal family would contradict the inversion lemma.
private theorem card_upperShadow_le_of_stable_family {σ : Type*} [Fintype σ] [DecidableEq σ]
    (e : σ ≃ Fin (Fintype.card σ)) (d : ℕ) (B L : Finset (σ →₀ ℕ))
    (hB : B ⊆ monomialDegreeSlice σ d) (hL : L ⊆ monomialDegreeSlice σ d)
    (hcard : L.card = B.card)
    (hterminal : IsMonomialColexInitial e d (monomialDegreeSlice σ d \ L))
    (hstable : ∀ (i : σ) {u v : σ →₀ ℕ}, u ∈ B → v ∈ monomialDegreeSlice σ d →
      v i = u i → (∃ j : σ, u j < v j ∧ ∀ t, e j < e t → u t = v t) → v ∈ B)
    {z s t : σ} (hz : ∀ i, e z ≤ e i) (hzs : e z < e s) (hst : e s < e t) :
    (monomialUpperShadow d L).card ≤ (monomialUpperShadow d B).card := by
  classical
  have third (i j : σ) (hij : e i < e j) : ∃ k : σ, k ≠ i ∧ k ≠ j := by
    by_cases hzi : z = i
    · by_cases hsj : s = j
      · exact ⟨t, fun h => (ne_of_lt (hzs.trans hst)) (congrArg e (hzi.trans h.symm)),
          fun h => (ne_of_lt hst) (congrArg e (hsj.trans h.symm))⟩
      · exact ⟨s, fun h => (ne_of_lt hzs) (congrArg e (hzi.trans h.symm)), hsj⟩
    · by_cases hzj : z = j
      · exact (not_lt_of_ge (hz i) (hzj.symm ▸ hij)).elim
      · exact ⟨z, hzi, hzj⟩
  have hstableL (i : σ) {u v : σ →₀ ℕ} (hu : u ∈ L) (hv : v ∈ monomialDegreeSlice σ d)
      (_ : v i = u i) (hlt : ∃ j : σ, u j < v j ∧ ∀ t, e j < e t → u t = v t) :
      v ∈ L := by
    by_contra hnot
    exact (Finset.mem_sdiff.mp (hterminal v (Finset.mem_sdiff.mpr ⟨hv, hnot⟩)
      u (memDegreeSlice.mp (hL hu)) hlt)).2 hu
  have transfer (C : Finset (σ →₀ ℕ)) (hC : C ⊆ monomialDegreeSlice σ d)
      (stable : ∀ (k : σ) {u v : σ →₀ ℕ}, u ∈ C → v ∈ monomialDegreeSlice σ d →
        v k = u k → (∃ j : σ, u j < v j ∧ ∀ t, e j < e t → u t = v t) → v ∈ C)
      {i j : σ} {m : σ →₀ ℕ} (hij : e i < e j) (hm : m ∈ C) (hi : 1 ≤ m i) :
      m - Finsupp.single i 1 + Finsupp.single j 1 ∈ C := by
    obtain ⟨k, hk₁, hk₂⟩ := third i j hij
    exact mem_transfer_of_stable_fibers e d C hC stable hk₁ hk₂ hij hm hi
  rw [card_upperShadow_eq_sum_supported e d L hL (transfer L hL hstableL),
    card_upperShadow_eq_sum_supported e d B hB (transfer B hB hstable)]
  apply Finset.sum_le_sum
  intro i _
  by_cases hiz : i = z
  · subst i
    have whole (C : Finset (σ →₀ ℕ)) :
        C.filter (fun m => ∀ t, 1 ≤ m t → e z ≤ e t) = C :=
      Finset.filter_true_of_mem (fun _ _ t _ => hz t)
    rw [whole L, whole B, hcard]
  · apply Finset.card_le_card
    intro v hv
    obtain ⟨hvL, hvSupported⟩ := Finset.mem_filter.mp hv
    refine Finset.mem_filter.mpr ⟨?_, hvSupported⟩
    by_contra hvB
    have hnot : ¬ B ⊆ L := fun h => hvB ((Finset.eq_of_subset_of_card_le h hcard.le).symm ▸ hvL)
    obtain ⟨u, huB, huL⟩ := Finset.not_subset.mp hnot
    have hlt := colex_lt_of_omitted_above e d L hL hterminal (hB huB) huL hvL
    have hvz := least_exponent_pos_of_stable_inversion e d B hB hstable hzs hst
      huB (hL hvL) hvB hlt
    exact hiz (e.injective (le_antisymm (hvSupported z hvz) (hz i)))

-- Inserting a fixed variable embeds the family into its shadow.
private theorem add_single_mem_upperShadow {σ : Type*} [Fintype σ] [DecidableEq σ]
    {d : ℕ} {A : Finset (σ →₀ ℕ)} (hA : A ⊆ monomialDegreeSlice σ d)
    {m : σ →₀ ℕ} (hm : m ∈ A) (i : σ) :
    m + Finsupp.single i 1 ∈ monomialUpperShadow d A := by
  apply memUpperShadow.mpr
  refine ⟨?_, i, ?_, ?_⟩
  · rw [map_add, Finsupp.degree_single, memDegreeSlice.mp (hA hm)]
  · simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.succ_le_succ_iff, Nat.zero_le]
  · simpa only [add_tsub_cancel_right] using hm

-- With two variables, inserting the least variable misses an insertion
-- into a member whose exponent at that variable is minimal.
private theorem card_add_one_le_upperShadow {σ : Type*} [Fintype σ] [DecidableEq σ]
    {d : ℕ} {A : Finset (σ →₀ ℕ)} (hA : A ⊆ monomialDegreeSlice σ d)
    (hAne : A.Nonempty) {z t : σ} (htz : t ≠ z) :
    A.card + 1 ≤ (monomialUpperShadow d A).card := by
  classical
  let f (m : σ →₀ ℕ) := m + Finsupp.single z 1
  have hf : Function.Injective f := fun _ _ h => add_right_cancel h
  let E := A.image (fun m => m z)
  have hE : E.Nonempty := hAne.image _
  obtain ⟨a, ha, hamin⟩ := Finset.mem_image.mp (Finset.min'_mem E hE)
  have hx : a + Finsupp.single t 1 ∉ A.image f := by
    intro hx
    obtain ⟨b, hb, he⟩ := Finset.mem_image.mp hx
    have hmin := Finset.min'_le E (b z) (Finset.mem_image_of_mem _ hb)
    have hez := congrArg (fun m : σ →₀ ℕ => m z) he
    simp only [f, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne htz.symm, add_zero] at hez
    omega
  have hsub : insert (a + Finsupp.single t 1) (A.image f) ⊆ monomialUpperShadow d A := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact add_single_mem_upperShadow hA ha t
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
      exact add_single_mem_upperShadow hA hb z
  simpa only [Finset.card_insert_of_notMem hx, Finset.card_image_of_injective _ hf]
    using Finset.card_le_card hsub

-- A terminal family is strongly stable even when there are fewer than
-- three variables, where fiber stability alone does not give transfers.
private theorem terminal_transfer {σ : Type*} [Fintype σ] [DecidableEq σ]
    (e : σ ≃ Fin (Fintype.card σ)) {d : ℕ} {L : Finset (σ →₀ ℕ)}
    (hL : L ⊆ monomialDegreeSlice σ d)
    (hterminal : IsMonomialColexInitial e d (monomialDegreeSlice σ d \ L))
    {i j : σ} {m : σ →₀ ℕ} (hij : e i < e j) (hm : m ∈ L) (hi : 1 ≤ m i) :
    m - Finsupp.single i 1 + Finsupp.single j 1 ∈ L := by
  let v := m - Finsupp.single i 1 + Finsupp.single j 1
  have him : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr hi
  have hdeg := congrArg (fun f : σ →₀ ℕ => f.degree) (tsub_add_cancel_of_le him)
  rw [map_add, Finsupp.degree_single, memDegreeSlice.mp (hL hm)] at hdeg
  have hv : v ∈ monomialDegreeSlice σ d := memDegreeSlice.mpr (by
    simpa only [v, map_add, Finsupp.degree_single] using hdeg)
  by_contra hn
  apply (Finset.mem_sdiff.mp (hterminal v (Finset.mem_sdiff.mpr ⟨hv, hn⟩)
    m (memDegreeSlice.mp (hL hm)) ?_)).2 hm
  refine ⟨j, ?_, fun t ht => ?_⟩
  · have hji : j ≠ i := fun h => (ne_of_lt hij) (congrArg e h.symm)
    simp only [v, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hji,
      Finsupp.single_eq_same, tsub_zero, Nat.lt_succ_self]
  · have hti : t ≠ i := fun h => (ne_of_lt (hij.trans ht)) (congrArg e h.symm)
    have htj : t ≠ j := fun h => (ne_of_lt ht) (congrArg e h.symm)
    simp only [v, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hti,
      Finsupp.single_eq_of_ne htj, tsub_zero, add_zero]

private theorem upperShadow_minimum_small {σ : Type*} [Fintype σ] [DecidableEq σ]
    (e : σ ≃ Fin (Fintype.card σ)) (d : ℕ) (A L : Finset (σ →₀ ℕ))
    (hA : A ⊆ monomialDegreeSlice σ d) (hL : L ⊆ monomialDegreeSlice σ d)
    (hcard : L.card = A.card)
    (hterminal : IsMonomialColexInitial e d (monomialDegreeSlice σ d \ L))
    (hn : Fintype.card σ < 3) :
    (monomialUpperShadow d L).card ≤ (monomialUpperShadow d A).card := by
  classical
  by_cases hAne : A.Nonempty
  · by_cases hn0 : Fintype.card σ = 0
    · letI : IsEmpty σ := Fintype.card_eq_zero_iff.mp hn0
      rw [card_upperShadow_eq_sum_supported e d L hL (terminal_transfer e hL hterminal),
        Finset.univ_eq_empty, Finset.sum_empty]
      exact Nat.zero_le _
    · let z := e.symm ⟨0, by omega⟩
      have hz : (e z).val = 0 := congrArg Fin.val (e.apply_symm_apply _)
      have hzAll : ∀ i, e z ≤ e i := fun i => by
        change (e z).val ≤ (e i).val
        omega
      have whole : L.filter (fun m => ∀ t, 1 ≤ m t → e z ≤ e t) = L :=
        Finset.filter_true_of_mem (fun _ _ t _ => hzAll t)
      rw [card_upperShadow_eq_sum_supported e d L hL (terminal_transfer e hL hterminal)]
      by_cases hn1 : Fintype.card σ = 1
      · have univ : (Finset.univ : Finset σ) = {z} := by
          ext i
          have hval : (e i).val = 0 := by have := (e i).isLt; omega
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          exact e.injective (Fin.ext (hval.trans hz.symm))
        rw [univ, Finset.sum_singleton, whole, hcard]
        apply Finset.card_le_card_of_injOn (fun m => m + Finsupp.single z 1)
        · exact fun _ hm => add_single_mem_upperShadow hA hm z
        · exact fun _ _ _ _ h => add_right_cancel h
      · let t := e.symm ⟨1, by omega⟩
        have ht : (e t).val = 1 := congrArg Fin.val (e.apply_symm_apply _)
        have htz : t ≠ z := fun h => by
          have he := congrArg (fun i => (e i).val) h
          omega
        have univ : (Finset.univ : Finset σ) = {z, t} := by
          ext i
          have hval : (e i).val = 0 ∨ (e i).val = 1 := by have := (e i).isLt; omega
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          exact hval.imp (fun h => e.injective (Fin.ext (h.trans hz.symm)))
            (fun h => e.injective (Fin.ext (h.trans ht.symm)))
        rw [univ, Finset.sum_pair htz.symm, whole, hcard]
        refine (Nat.add_le_add_left ?_ _).trans (card_add_one_le_upperShadow hA hAne htz)
        apply Finset.card_le_one.mpr
        have single (m : σ →₀ ℕ)
            (hm : m ∈ L.filter (fun m => ∀ i, 1 ≤ m i → e t ≤ e i)) :
            m = Finsupp.single t d := by
          obtain ⟨hmL, hs⟩ := Finset.mem_filter.mp hm
          have heq : m = Finsupp.single t (m t) := by
            ext i
            by_cases hit : i = t
            · subst i
              rw [Finsupp.single_eq_same]
            · have hi : (e i).val < 1 := by
                have hne : (e i).val ≠ 1 := fun h => hit (e.injective (Fin.ext (h.trans ht.symm)))
                have := (e i).isLt
                omega
              have hzero : m i = 0 := by
                by_contra hne
                have hle := hs i (Nat.one_le_iff_ne_zero.mpr hne)
                change (e t).val ≤ (e i).val at hle
                omega
              rw [Finsupp.single_eq_of_ne hit, hzero]
          have hd := memDegreeSlice.mp (hL hmL)
          rw [heq, Finsupp.degree_single] at hd
          exact heq.trans (congrArg (Finsupp.single t) hd)
        exact fun a ha b hb => (single a ha).trans (single b hb).symm
  · have ha : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hAne
    have hl : L = ∅ := Finset.card_eq_zero.mp (hcard.trans (ha ▸ Finset.card_empty))
    rw [ha, hl]

universe u in
private theorem upperShadow_minimum_by_card (n : ℕ) :
    ∀ {σ : Type u} [Fintype σ] [DecidableEq σ], Fintype.card σ = n →
      ∀ (e : σ ≃ Fin (Fintype.card σ)) (d : ℕ) (A L : Finset (σ →₀ ℕ)),
        A ⊆ monomialDegreeSlice σ d → L ⊆ monomialDegreeSlice σ d → L.card = A.card →
        IsMonomialColexInitial e d (monomialDegreeSlice σ d \ L) →
        (monomialUpperShadow d L).card ≤ (monomialUpperShadow d A).card := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro σ _ _ hn e d A L hA hL hcard hterminal
    by_cases hsmall : n < 3
    · exact upperShadow_minimum_small e d A L hA hL hcard hterminal (hn.symm ▸ hsmall)
    obtain ⟨B, hB, hBA, hshadow, hstable⟩ := exists_stable_shadow_family e d A hA
      (fun i r k R T hR hT hc ht => by
        have hlt : Fintype.card (otherVariables i) < n := by
          rw [← hn]
          exact Fintype.card_lt_of_injective_not_surjective
            Subtype.val Subtype.val_injective (fun h => by
              obtain ⟨j, hj⟩ := h i
              exact j.property hj)
        exact ih _ hlt rfl r k R T hR hT hc ht)
    let z := e.symm ⟨0, by omega⟩
    let s := e.symm ⟨1, by omega⟩
    let t := e.symm ⟨2, by omega⟩
    have hz : (e z).val = 0 := congrArg Fin.val (e.apply_symm_apply _)
    have hs : (e s).val = 1 := congrArg Fin.val (e.apply_symm_apply _)
    have ht : (e t).val = 2 := congrArg Fin.val (e.apply_symm_apply _)
    have hzAll : ∀ i, e z ≤ e i := fun i => by
      change (e z).val ≤ (e i).val
      omega
    have hzs : e z < e s := by change (e z).val < (e s).val; omega
    have hst : e s < e t := by change (e s).val < (e t).val; omega
    exact (card_upperShadow_le_of_stable_family e d B L hB hL
      (hcard.trans hBA.symm) hterminal hstable hzAll hzs hst).trans hshadow

#print axioms card_upperShadow_le_of_stable_family
#print axioms least_exponent_pos_of_stable_inversion
#print axioms card_upperShadow_eq_sum_supported
#print axioms card_upperShadow_eq_card_admissible_pairs
#print axioms mem_transfer_of_stable_fibers
#print axioms least_predecessor_mem_of_transfer
#print axioms exists_stable_shadow_family
#print axioms exists_strict_colex_rank
#print axioms exists_restricted_indexing
#print axioms card_eq_of_equal_exponent_fibers
#print axioms mem_of_terminal_exponent_fiber
#print axioms card_upperShadow_le_of_terminal_fibers
#print axioms exists_terminal_replacement
#print axioms exists_terminal_card_eq
#print axioms exists_restricted_fiber
#print axioms card_upperShadow_le_of_fiberwise
#print axioms card_lifted_terminal_union_le
#print axioms fixedExponentShadowDecomposition_aux
#print axioms fixedExponentDegreeFiber_aux
#print axioms fixedExponentUpperShadow_aux

end MacaulayUpperShadowProofs

/-- A terminal segment minimizes the upper shadow among equally sized multiset families.

Source: Clements and Lindström, J. Combinatorial Theory 7 (1969), 230–238, the unrestricted Macaulay inclusion. -/
theorem card_monomialUpperShadow_le_of_colex_compl_aux {σ : Type*} [Fintype σ] [DecidableEq σ]
    (e : σ ≃ Fin (Fintype.card σ)) (d : ℕ) (A L : Finset (σ →₀ ℕ))
    (hA : A ⊆ monomialDegreeSlice σ d) (hL : L ⊆ monomialDegreeSlice σ d)
    (hcard : L.card = A.card)
    (hterminal : IsMonomialColexInitial e d (monomialDegreeSlice σ d \ L)) :
    (monomialUpperShadow d L).card ≤ (monomialUpperShadow d A).card := by
  exact MacaulayUpperShadowProofs.upperShadow_minimum_by_card
    (Fintype.card σ) rfl e d A L hA hL hcard hterminal

#print axioms card_monomialUpperShadow_le_of_colex_compl_aux

#print axioms exists_monomialColexInitial_card_eq_aux
#print axioms card_monomialColexSuccessors_add_card_upperShadow_aux
#print axioms upperShadow_terminal
#print axioms terminal_subset_of_card_le
#print axioms mem_upperShadow_fiber

end HodgeLean.Foundations.Library.Hilbert
