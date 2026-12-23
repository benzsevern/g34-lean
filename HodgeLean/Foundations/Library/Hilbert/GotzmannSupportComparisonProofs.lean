module

public import HodgeLean.Foundations.Library.Hilbert.GotzmannSupportComparisonDefs
public import HodgeLean.Foundations.Library.Hilbert.MacaulayColexStepsDefs
import all HodgeLean.Foundations.Library.Hilbert.MacaulayUpperShadowProofs
meta import Batteries.Tactic.OpenPrivate

@[expose] public section

namespace HodgeLean.Foundations.Library.Hilbert

open private memDegreeSlice upperShadow_terminal terminal_subset_of_card_le
  from HodgeLean.Foundations.Library.Hilbert.MacaulayUpperShadowProofs

open private otherVariables liftFixedExponent liftFixedExponent_at liftFixedExponent_other
  liftFixedExponent_degree liftFixedExponent_injective exists_restricted_fiber
  exists_terminal_replacement card_eq_of_equal_exponent_fibers mem_of_terminal_exponent_fiber
  memUpperShadow add_single_mem_upperShadow exists_restricted_indexing colex_lt_of_omitted_above
  from HodgeLean.Foundations.Library.Hilbert.MacaulayUpperShadowProofs

private def IsUpwardStable {σ : Type*} [Fintype σ]
    (e : σ ≃ Fin (Fintype.card σ)) (A : Finset (σ →₀ ℕ)) : Prop :=
  ∀ ⦃u v : σ →₀ ℕ⦄ ⦃i j : σ⦄, u ∈ A → e i < e j →
    v + Finsupp.single i 1 = u + Finsupp.single j 1 → v ∈ A

private theorem upwardStable_complement {σ : Type*} [Fintype σ] [DecidableEq σ]
    (e : σ ≃ Fin (Fintype.card σ)) (d : ℕ) (B : Finset (σ →₀ ℕ))
    (hstable : IsMonomialDownwardStable e B) :
    IsUpwardStable e (monomialDegreeSlice σ d \ B) := by
  intro u v i j hu hij hstep
  have hdeg := congrArg Finsupp.degree hstep
  rw [map_add, map_add, Finsupp.degree_single, Finsupp.degree_single] at hdeg
  refine Finset.mem_sdiff.mpr ⟨memDegreeSlice.mpr
    ((Nat.add_right_cancel hdeg).trans (memDegreeSlice.mp (Finset.mem_sdiff.mp hu).1)), ?_⟩
  intro hv
  apply (Finset.mem_sdiff.mp hu).2
  have hji : j ≠ i := fun h => (ne_of_lt hij) (congrArg e h.symm)
  have hj := congrArg (fun m : σ →₀ ℕ => m j) hstep
  simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hji, Finsupp.single_eq_same,
    add_zero] at hj
  have hx : v - Finsupp.single j 1 + Finsupp.single i 1 = u := by
    rw [add_comm _ (Finsupp.single i 1), ← add_tsub_assoc_of_le
      (Finsupp.single_le_iff.mpr (show 1 ≤ v j by omega)), add_comm, hstep,
      add_tsub_cancel_right]
  exact hx ▸ hstable hv hij (by omega)

private theorem mem_supportTail {σ : Type*} [Fintype σ]
    {e : σ ≃ Fin (Fintype.card σ)} {B : Finset (σ →₀ ℕ)} {i : σ} {m : σ →₀ ℕ} :
    m ∈ monomialSupportTail e B i ↔ m ∈ B ∧ ∀ j ∈ m.support, e i ≤ e j := by
  simp only [monomialSupportTail, Finset.mem_filter]

private theorem supportTail_complement_card {σ : Type*} [Fintype σ] [DecidableEq σ]
    (e : σ ≃ Fin (Fintype.card σ)) (d : ℕ) (B : Finset (σ →₀ ℕ))
    (hB : B ⊆ monomialDegreeSlice σ d) (i : σ) :
    (monomialSupportTail e (monomialDegreeSlice σ d \ B) i).card +
      (monomialSupportTail e B i).card =
        (monomialSupportTail e (monomialDegreeSlice σ d) i).card := by
  have hsub : monomialSupportTail e B i ⊆ monomialSupportTail e (monomialDegreeSlice σ d) i :=
    fun _ hm => mem_supportTail.mpr
      ⟨hB (mem_supportTail.mp hm).1, (mem_supportTail.mp hm).2⟩
  have heq : monomialSupportTail e (monomialDegreeSlice σ d \ B) i =
      monomialSupportTail e (monomialDegreeSlice σ d) i \ monomialSupportTail e B i := by
    ext m
    simp only [mem_supportTail, Finset.mem_sdiff]
    tauto
  rw [heq, Finset.card_sdiff_add_card_eq_card hsub]

private theorem lift_exchange {σ : Type*} [DecidableEq σ] (z : σ) (k : ℕ)
    (j : otherVariables z) (a b : otherVariables z →₀ ℕ)
    (hab : b = a + Finsupp.single j 1) :
    liftFixedExponent z k b + Finsupp.single z 1 =
      liftFixedExponent z (k + 1) a + Finsupp.single j.val 1 := by
  let incl : otherVariables z ↪ σ := ⟨Subtype.val, Subtype.val_injective⟩
  change b.embDomain incl + Finsupp.single z k + Finsupp.single z 1 =
    a.embDomain incl + Finsupp.single z (k + 1) + Finsupp.single (incl j) 1
  rw [hab, Finsupp.embDomain_add, Finsupp.embDomain_single, add_assoc
    (a.embDomain incl + Finsupp.single (incl j) 1), ← Finsupp.single_add]
  ac_rfl

-- Bigatti's fiber compression preserves transfers out of the fixed least variable.
private theorem compressed_least_transfer {σ : Type*} [Fintype σ] [DecidableEq σ]
    (e : σ ≃ Fin (Fintype.card σ)) (d : ℕ) (z : σ)
    (r : otherVariables z ≃ Fin (Fintype.card (otherVariables z)))
    (A C : Finset (σ →₀ ℕ)) (hA : A ⊆ monomialDegreeSlice σ d)
    (hstable : IsUpwardStable e A)
    (T : ℕ → Finset (otherVariables z →₀ ℕ))
    (hT : ∀ k, T k ⊆ monomialDegreeSlice (otherVariables z) (d - k))
    (hterm : ∀ k, IsMonomialColexInitial r (d - k)
      (monomialDegreeSlice (otherVariables z) (d - k) \ T k))
    (hcard : ∀ k, (T k).card = (A.filter (fun m => m z = k)).card)
    (himage : ∀ k, (T k).image (liftFixedExponent z k) = C.filter (fun m => m z = k))
    (hz : ∀ t : otherVariables z, e z < e t.val)
    (j : otherVariables z)
    (k : ℕ) (hk : k + 1 ≤ d) {a : otherVariables z →₀ ℕ} (ha : a ∈ T (k + 1)) :
    liftFixedExponent z k (a + Finsupp.single j 1) ∈ C := by
  have hd : d - (k + 1) + 1 = d - k := by omega
  have hk₀ : d - k + k = d := by omega
  have hk₁ : d - (k + 1) + (k + 1) = d := by omega
  obtain ⟨P, hP, hPim⟩ := exists_restricted_fiber z (d - (k + 1)) (k + 1)
    A (hk₁.symm ▸ hA)
  obtain ⟨Q, hQ, hQim⟩ := exists_restricted_fiber z (d - k) k A (hk₀.symm ▸ hA)
  have hPQ : monomialUpperShadow (d - (k + 1)) P ⊆ Q := by
    intro b hb
    obtain ⟨_, t, ht, hbP⟩ := memUpperShadow.mp hb
    let c := b - Finsupp.single t 1
    have hc : b = c + Finsupp.single t 1 :=
      (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr ht)).symm
    have hcz : liftFixedExponent z (k + 1) c ∈ A := by
      have hm : liftFixedExponent z (k + 1) c ∈ P.image (liftFixedExponent z (k + 1)) :=
        Finset.mem_image.mpr ⟨c, hbP, rfl⟩
      rw [hPim] at hm
      exact (Finset.mem_filter.mp hm).1
    have hbz : liftFixedExponent z k b ∈ A := by
      exact hstable hcz (hz t) (lift_exchange z k t c b hc)
    have hm : liftFixedExponent z k b ∈ A.filter (fun m => m z = k) :=
      Finset.mem_filter.mpr ⟨hbz, liftFixedExponent_at z k b⟩
    rw [← hQim] at hm
    obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hm
    exact liftFixedExponent_injective z k he ▸ hu
  have hPcard : (T (k + 1)).card = P.card := by
    rw [hcard, ← hPim, Finset.card_image_of_injective _ (liftFixedExponent_injective z (k + 1))]
  have hQcard : Q.card = (T k).card := by
    rw [hcard, ← hQim, Finset.card_image_of_injective _ (liftFixedExponent_injective z k)]
  have hmin := card_monomialUpperShadow_le_of_colex_compl_aux r (d - (k + 1))
    P (T (k + 1)) hP (hT (k + 1)) hPcard (hterm (k + 1))
  have hbound := hmin.trans ((Finset.card_le_card hPQ).trans hQcard.le)
  have hs : monomialUpperShadow (d - (k + 1)) (T (k + 1)) ⊆ T k := by
    apply terminal_subset_of_card_le r (d - k)
    · intro m hm
      exact memDegreeSlice.mpr ((memUpperShadow.mp hm).1.trans hd)
    · exact hT k
    · have h := upperShadow_terminal r _ _ (hterm (k + 1))
      rwa [hd] at h
    · exact hterm k
    · exact hbound
  have hm : liftFixedExponent z k (a + Finsupp.single j 1) ∈
      (T k).image (liftFixedExponent z k) :=
    Finset.mem_image.mpr ⟨_, hs (add_single_mem_upperShadow (hT (k + 1)) ha j), rfl⟩
  rw [himage] at hm
  exact (Finset.mem_filter.mp hm).1

private theorem card_zero_fiber_le {σ : Type*} [Fintype σ] [DecidableEq σ]
    (e : σ ≃ Fin (Fintype.card σ)) (d : ℕ) (z : σ)
    (r : otherVariables z ≃ Fin (Fintype.card (otherVariables z)))
    (hr : ∀ j t : otherVariables z, r j < r t ↔ e j.val < e t.val)
    (hz : ∀ t : otherVariables z, e z < e t.val) (s : otherVariables z)
    (hs : ∀ t : otherVariables z, e s.val ≤ e t.val)
    (A L : Finset (σ →₀ ℕ)) (hA : A ⊆ monomialDegreeSlice σ d)
    (hL : L ⊆ monomialDegreeSlice σ d) (hstable : IsUpwardStable e A)
    (hterm : IsMonomialColexInitial e d (monomialDegreeSlice σ d \ L))
    (hcard : L.card ≤ A.card) :
    (L.filter fun m => m z = 0).card ≤ (A.filter fun m => m z = 0).card := by
  obtain ⟨C, hC, hf⟩ := exists_terminal_replacement z r d A hA
  choose T hT htermT hcardT himage using hf
  have hcards (k : ℕ) : (C.filter fun m => m z = k).card =
      (A.filter fun m => m z = k).card := by
    rw [← himage, Finset.card_image_of_injective _ (liftFixedExponent_injective z k), hcardT]
  have hCA : C.card = A.card := card_eq_of_equal_exponent_fibers z C A hcards
  rw [← hcards 0]
  by_contra! hbad
  obtain ⟨v, hv, hvC'⟩ := Finset.not_subset.mp
    (fun h => (not_le_of_gt hbad) (Finset.card_le_card h))
  obtain ⟨hvL, hvz⟩ := Finset.mem_filter.mp hv
  have hvC : v ∉ C := fun h => hvC' (Finset.mem_filter.mpr ⟨h, hvz⟩)
  have hCL : C ⊆ L := by
    intro u hu
    by_contra huL
    let G := C.filter fun w => ∀ t : σ, e s.val < e t → w t = u t
    have huG : u ∈ G := Finset.mem_filter.mpr ⟨hu, fun _ _ => rfl⟩
    obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image G (fun w => w z) ⟨u, huG⟩
    obtain ⟨hwC, hwu⟩ := Finset.mem_filter.mp hw
    have hwz : w z = 0 := by
      by_contra hn
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
      have hwim : w ∈ (T (k + 1)).image (liftFixedExponent z (k + 1)) := by
        rw [himage]
        exact Finset.mem_filter.mpr ⟨hwC, hk⟩
      obtain ⟨a, ha, haw⟩ := Finset.mem_image.mp hwim
      have hkdeg : k + 1 ≤ d := by
        have hb := Finsupp.degree_strictMono.monotone
          (Finsupp.single_le_iff.mpr (le_refl (w z)) : Finsupp.single z (w z) ≤ w)
        rwa [Finsupp.degree_single, memDegreeSlice.mp (hC hwC), hk] at hb
      let b := liftFixedExponent z k (a + Finsupp.single s 1)
      have hbC : b ∈ C :=
        compressed_least_transfer e d z r A C hA hstable T hT htermT hcardT himage hz s k hkdeg ha
      have hbG : b ∈ G := Finset.mem_filter.mpr ⟨hbC, fun t ht => by
        have htz : t ≠ z := fun h => (not_lt_of_ge (hz s).le) (h ▸ ht)
        have hts : (⟨t, htz⟩ : otherVariables z) ≠ s := fun h =>
          (ne_of_gt ht) (congrArg (fun q : otherVariables z => e q.val) h)
        let t' : otherVariables z := ⟨t, htz⟩
        calc
          b t = (a + Finsupp.single s 1 : otherVariables z →₀ ℕ) t' :=
            liftFixedExponent_other k (a + Finsupp.single s 1) t'
          _ = a t' := by
            rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (show t' ≠ s from hts), add_zero]
          _ = w t := (liftFixedExponent_other (k + 1) a t').symm.trans
            (congrArg (fun m : σ →₀ ℕ => m t) haw)
          _ = u t := hwu t ht⟩
      have h := hmin b hbG
      change w z ≤ b z at h
      rw [hk, show b z = k from liftFixedExponent_at _ _ _] at h
      omega
    obtain ⟨j, hj, hagree⟩ := colex_lt_of_omitted_above e d L hL hterm (hC hu) huL hvL
    have hsj : e s.val < e j := by
      by_contra! hjs
      have hother : ∀ q : σ, q ≠ s.val → w q = v q := by
        intro q hqs
        by_cases hqz : q = z
        · rw [hqz, hwz, hvz]
        · have hsq := lt_of_le_of_ne (hs ⟨q, hqz⟩)
            (fun hh => hqs (e.injective hh.symm))
          exact (hwu q hsq).trans (hagree q (hjs.trans_lt hsq))
      have hdeg : (∑ q : σ, w q) = ∑ q : σ, v q := by
        rw [← Finsupp.degree_eq_sum, ← Finsupp.degree_eq_sum,
          memDegreeSlice.mp (hC hwC), memDegreeSlice.mp (hL hvL)]
      have hsum : ∑ q ∈ Finset.univ.erase s.val, w q =
          ∑ q ∈ Finset.univ.erase s.val, v q := by
        exact Finset.sum_congr rfl (fun q hq => hother q (Finset.mem_erase.mp hq).1)
      rw [← Finset.add_sum_erase Finset.univ (fun q => w q) (Finset.mem_univ s.val),
        ← Finset.add_sum_erase Finset.univ (fun q => v q) (Finset.mem_univ s.val)] at hdeg
      have hwv : w = v := by
        ext q
        by_cases hq : q = s.val
        · subst q
          omega
        · exact hother q hq
      exact hvC (hwv ▸ hwC)
    have hcmp : ∃ j, w j < v j ∧ ∀ t, e j < e t → w t = v t :=
      ⟨j, (hwu j hsj).trans_lt hj, fun t ht => (hwu t (hsj.trans ht)).trans (hagree t ht)⟩
    exact hvC (mem_of_terminal_exponent_fiber z e r hr d C hC
      (fun k => ⟨T k, htermT k, himage k⟩) hwC (hL hvL) (hvz.trans hwz.symm) hcmp)
  exact (not_lt_of_ge (hCA.symm ▸ hcard))
    (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hCL, fun he => hvC (he.symm ▸ hvL)⟩))

-- On the zero fiber, lifting preserves the colex comparison and all cutoffs
-- above the deleted variable.
private theorem terminal_zero_fiber {σ : Type*} [Fintype σ] [DecidableEq σ]
    (e : σ ≃ Fin (Fintype.card σ)) (d : ℕ) (z : σ)
    (r : otherVariables z ≃ Fin (Fintype.card (otherVariables z)))
    (hr : ∀ j t : otherVariables z, r j < r t ↔ e j.val < e t.val)
    (L : Finset (σ →₀ ℕ)) (P : Finset (otherVariables z →₀ ℕ))
    (hterm : IsMonomialColexInitial e d (monomialDegreeSlice σ d \ L))
    (him : P.image (liftFixedExponent z 0) = L.filter (fun m => m z = 0)) :
    IsMonomialColexInitial r d (monomialDegreeSlice (otherVariables z) d \ P) := by
  intro v hv u hdeg hlt
  obtain ⟨hvd, hvP⟩ := Finset.mem_sdiff.mp hv
  refine Finset.mem_sdiff.mpr ⟨memDegreeSlice.mpr hdeg, ?_⟩
  intro huP
  have huL : liftFixedExponent z 0 u ∈ L := by
    have h : liftFixedExponent z 0 u ∈ P.image (liftFixedExponent z 0) :=
      Finset.mem_image.mpr ⟨u, huP, rfl⟩
    rw [him] at h
    exact (Finset.mem_filter.mp h).1
  have hvL : liftFixedExponent z 0 v ∉ L := by
    intro h
    have hm : liftFixedExponent z 0 v ∈ L.filter (fun m => m z = 0) :=
      Finset.mem_filter.mpr ⟨h, liftFixedExponent_at z 0 v⟩
    rw [← him] at hm
    obtain ⟨v', hv', he⟩ := Finset.mem_image.mp hm
    exact hvP (liftFixedExponent_injective z 0 he ▸ hv')
  have hdv : (liftFixedExponent z 0 v).degree = d := by
    rw [liftFixedExponent_degree, memDegreeSlice.mp hvd, add_zero]
  have hdu : (liftFixedExponent z 0 u).degree = d := by
    rw [liftFixedExponent_degree, hdeg, add_zero]
  obtain ⟨j, hj, heq⟩ := hlt
  have hcmp : ∃ t : σ, liftFixedExponent z 0 u t < liftFixedExponent z 0 v t ∧
      ∀ q, e t < e q → liftFixedExponent z 0 u q = liftFixedExponent z 0 v q := by
    refine ⟨j.val, ?_, fun q hq => ?_⟩
    · simpa only [liftFixedExponent_other] using hj
    · by_cases hqz : q = z
      · subst q
        rw [liftFixedExponent_at, liftFixedExponent_at]
      · exact (liftFixedExponent_other 0 u ⟨q, hqz⟩).trans
          ((heq ⟨q, hqz⟩ ((hr j ⟨q, hqz⟩).mpr hq)).trans
            (liftFixedExponent_other 0 v ⟨q, hqz⟩).symm)
  exact (Finset.mem_sdiff.mp
    (hterm _ (Finset.mem_sdiff.mpr ⟨memDegreeSlice.mpr hdv, hvL⟩) _ hdu hcmp)).2 huL

private theorem upwardStable_zero_fiber {σ : Type*} [Fintype σ] [DecidableEq σ]
    (e : σ ≃ Fin (Fintype.card σ)) (z : σ)
    (r : otherVariables z ≃ Fin (Fintype.card (otherVariables z)))
    (hr : ∀ j t : otherVariables z, r j < r t ↔ e j.val < e t.val)
    (A : Finset (σ →₀ ℕ)) (P : Finset (otherVariables z →₀ ℕ))
    (hstable : IsUpwardStable e A)
    (him : P.image (liftFixedExponent z 0) = A.filter (fun m => m z = 0)) :
    IsUpwardStable r P := by
  intro u v i j hu hij he
  have huA : liftFixedExponent z 0 u ∈ A := by
    have hm : liftFixedExponent z 0 u ∈ P.image (liftFixedExponent z 0) :=
      Finset.mem_image.mpr ⟨u, hu, rfl⟩
    rw [him] at hm
    exact (Finset.mem_filter.mp hm).1
  have he' : liftFixedExponent z 0 v + Finsupp.single i.val 1 =
      liftFixedExponent z 0 u + Finsupp.single j.val 1 := by
    let incl : otherVariables z ↪ σ := ⟨Subtype.val, Subtype.val_injective⟩
    change (v.embDomain incl + Finsupp.single z 0) + Finsupp.single (incl i) 1 =
      (u.embDomain incl + Finsupp.single z 0) + Finsupp.single (incl j) 1
    simpa only [Finsupp.embDomain_add, Finsupp.embDomain_single, Finsupp.single_zero, add_zero]
      using congrArg (Finsupp.embDomain incl) he
  have hv := hstable huA ((hr i j).mp hij) he'
  have hm : liftFixedExponent z 0 v ∈ A.filter (fun m => m z = 0) :=
    Finset.mem_filter.mpr ⟨hv, liftFixedExponent_at z 0 v⟩
  rw [← him] at hm
  obtain ⟨w, hw, hew⟩ := Finset.mem_image.mp hm
  exact liftFixedExponent_injective z 0 hew ▸ hw

private theorem supportTail_zero_fiber_card {σ : Type*} [Fintype σ] [DecidableEq σ]
    (e : σ ≃ Fin (Fintype.card σ)) (z : σ)
    (r : otherVariables z ≃ Fin (Fintype.card (otherVariables z)))
    (hr : ∀ j t : otherVariables z, r j < r t ↔ e j.val < e t.val)
    (A : Finset (σ →₀ ℕ)) (P : Finset (otherVariables z →₀ ℕ))
    (him : P.image (liftFixedExponent z 0) = A.filter (fun m => m z = 0))
    (i : otherVariables z) (hzi : e z < e i.val) :
    (monomialSupportTail r P i).card = (monomialSupportTail e A i.val).card := by
  have htail (m : otherVariables z →₀ ℕ) :
      (∀ j ∈ m.support, r i ≤ r j) ↔
      ∀ j ∈ (liftFixedExponent z 0 m).support, e i.val ≤ e j := by
    constructor
    · intro h j hj
      have hjz : j ≠ z := by
        intro hjz
        subst j
        exact Finsupp.mem_support_iff.mp hj (liftFixedExponent_at z 0 m)
      have hmem : (⟨j, hjz⟩ : otherVariables z) ∈ m.support := by
        apply Finsupp.mem_support_iff.mpr
        rw [← liftFixedExponent_other 0 m ⟨j, hjz⟩]
        exact Finsupp.mem_support_iff.mp hj
      exact le_of_not_gt (fun hlt => (not_lt_of_ge (h _ hmem)) ((hr _ _).mpr hlt))
    · intro h j hj
      have hmem : j.val ∈ (liftFixedExponent z 0 m).support := by
        apply Finsupp.mem_support_iff.mpr
        rw [liftFixedExponent_other]
        exact Finsupp.mem_support_iff.mp hj
      exact le_of_not_gt (fun hlt => (not_lt_of_ge (h _ hmem)) ((hr _ _).mp hlt))
  have hEq : (monomialSupportTail r P i).image (liftFixedExponent z 0) =
      monomialSupportTail e A i.val := by
    ext m
    constructor
    · intro hm
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨huP, hus⟩ := mem_supportTail.mp hu
      have huA : liftFixedExponent z 0 u ∈ A.filter (fun w => w z = 0) := by
        rw [← him]
        exact Finset.mem_image.mpr ⟨u, huP, rfl⟩
      exact mem_supportTail.mpr ⟨(Finset.mem_filter.mp huA).1, (htail u).mp hus⟩
    · intro hm
      obtain ⟨hmA, hms⟩ := mem_supportTail.mp hm
      have hzero : m z = 0 := by
        by_contra hn
        exact (not_le_of_gt hzi) (hms z (Finsupp.mem_support_iff.mpr hn))
      have hu : m ∈ P.image (liftFixedExponent z 0) := by
        rw [him]
        exact Finset.mem_filter.mpr ⟨hmA, hzero⟩
      obtain ⟨u, huP, rfl⟩ := Finset.mem_image.mp hu
      exact Finset.mem_image.mpr ⟨u, mem_supportTail.mpr ⟨huP, (htail u).mpr hms⟩, rfl⟩
  rw [← hEq, Finset.card_image_of_injective _ (liftFixedExponent_injective z 0)]

-- Bigatti's comparison, written with reversed ranks and the colex terminal family.
private theorem terminal_supportTail_comparison (n : ℕ) :
    ∀ {σ : Type*} [Fintype σ] [DecidableEq σ], Fintype.card σ = n →
    ∀ (e : σ ≃ Fin (Fintype.card σ)) (d : ℕ) (A L : Finset (σ →₀ ℕ)),
      A ⊆ monomialDegreeSlice σ d → L ⊆ monomialDegreeSlice σ d →
      IsUpwardStable e A →
      IsMonomialColexInitial e d (monomialDegreeSlice σ d \ L) →
      L.card ≤ A.card → ∀ i : σ,
      (monomialSupportTail e L i).card ≤ (monomialSupportTail e A i).card := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro σ _ _ hn e d A L hA hL hstable hterm hcard i
    classical
    obtain ⟨z, _, hz⟩ := Finset.exists_min_image (Finset.univ : Finset σ) e
      ⟨i, Finset.mem_univ i⟩
    have hz' (t : otherVariables z) : e z < e t.val :=
      lt_of_le_of_ne (hz t.val (Finset.mem_univ t.val))
        (fun h => t.property (e.injective h.symm))
    by_cases hiz : i = z
    · subst i
      have hwhole (F : Finset (σ →₀ ℕ)) : monomialSupportTail e F z = F := by
        ext m
        exact ⟨fun hm => (mem_supportTail.mp hm).1,
          fun hm => mem_supportTail.mpr ⟨hm, fun t _ => hz t (Finset.mem_univ t)⟩⟩
      rwa [hwhole, hwhole]
    · let i' : otherVariables z := ⟨i, hiz⟩
      obtain ⟨s, _, hs⟩ := Finset.exists_min_image (Finset.univ : Finset (otherVariables z))
        (fun t => e t.val) ⟨i', Finset.mem_univ i'⟩
      obtain ⟨r, hr⟩ := exists_restricted_indexing z e
      have hzero := card_zero_fiber_le e d z r hr hz' s
        (fun t => hs t (Finset.mem_univ t)) A L hA hL hstable hterm hcard
      obtain ⟨P, hP, hPim⟩ := exists_restricted_fiber z d 0 A hA
      obtain ⟨Q, hQ, hQim⟩ := exists_restricted_fiber z d 0 L hL
      have hPQ : Q.card ≤ P.card := by
        rwa [← hPim, ← hQim,
          Finset.card_image_of_injective _ (liftFixedExponent_injective z 0),
          Finset.card_image_of_injective _ (liftFixedExponent_injective z 0)] at hzero
      have hn' : Fintype.card (otherVariables z) < n := by
        rw [← hn]
        exact Fintype.card_lt_of_injective_not_surjective
          Subtype.val Subtype.val_injective (fun h => by
            obtain ⟨j, hj⟩ := h z
            exact j.property hj)
      have h := ih _ hn' rfl r d P Q hP hQ
        (upwardStable_zero_fiber e z r hr A P hstable hPim)
        (terminal_zero_fiber e d z r hr L Q hterm hQim) hPQ i'
      rwa [supportTail_zero_fiber_card e z r hr L Q hQim i' (hz' i'),
        supportTail_zero_fiber_card e z r hr A P hPim i' (hz' i')] at h

/-- A colex initial segment dominates the support-tail counts of a downward stable family
of the same size.
Source: Bigatti, Upper bounds for the Betti numbers of a given Hilbert function,
Comm. Algebra 21 (1993), 2317–2334, Theorem 2.1. -/
theorem card_monomialSupportTail_le_of_colexInitial_aux {σ : Type*} [Fintype σ]
    (e : σ ≃ Fin (Fintype.card σ)) (d : ℕ) (B L : Finset (σ →₀ ℕ))
    (hB : ∀ m ∈ B, m.degree = d) (hL : ∀ m ∈ L, m.degree = d)
    (hstable : IsMonomialDownwardStable e B) (hinit : IsMonomialColexInitial e d L)
    (hcard : L.card = B.card) (i : σ) :
    (monomialSupportTail e B i).card ≤ (monomialSupportTail e L i).card := by
  classical
  let D := monomialDegreeSlice σ d
  have hB' : B ⊆ D := fun m hm => memDegreeSlice.mpr (hB m hm)
  have hL' : L ⊆ D := fun m hm => memDegreeSlice.mpr (hL m hm)
  have hterm : IsMonomialColexInitial e d (D \ (D \ L)) := by
    rwa [Finset.sdiff_sdiff_eq_self hL']
  have hcard' : (D \ L).card ≤ (D \ B).card := by
    rw [Finset.card_sdiff_of_subset hL', Finset.card_sdiff_of_subset hB', hcard]
  have h := terminal_supportTail_comparison (Fintype.card σ) rfl e d (D \ B) (D \ L)
    Finset.sdiff_subset Finset.sdiff_subset (upwardStable_complement e d B hstable)
    hterm hcard' i
  have hb := supportTail_complement_card e d B hB' i
  have hl := supportTail_complement_card e d L hL' i
  change (monomialSupportTail e (D \ L) i).card ≤
    (monomialSupportTail e (D \ B) i).card at h
  change (monomialSupportTail e (D \ B) i).card + (monomialSupportTail e B i).card =
    (monomialSupportTail e D i).card at hb
  change (monomialSupportTail e (D \ L) i).card + (monomialSupportTail e L i).card =
    (monomialSupportTail e D i).card at hl
  omega

/-- Count successors above a rank by their unique least occupied variable.
Source: Bigatti, Upper bounds for the Betti numbers of a given Hilbert function,
Comm. Algebra 21 (1993), 2317–2334, Proposition 1.3(i), with ranks reversed. -/
theorem card_monomialSuccessorTail_eq_sum_aux {σ : Type*} [Fintype σ]
    (e : σ ≃ Fin (Fintype.card σ)) (d : ℕ) (B : Finset (σ →₀ ℕ))
    (hB : ∀ m ∈ B, m.degree = d) (hstable : IsMonomialDownwardStable e B) (i : σ) :
    (monomialSupportTail e (monomialColexSuccessors d B) i).card =
      ∑ j ∈ (Finset.univ.filter fun j => e i ≤ e j), (monomialSupportTail e B j).card := by
  classical
  rw [← Finset.card_sigma]
  let ranks := Finset.univ.filter fun j => e i ≤ e j
  let insertVar (p : Σ _ : σ, σ →₀ ℕ) := p.2 + Finsupp.single p.1 1
  have positive (p : Σ _ : σ, σ →₀ ℕ) : 1 ≤ insertVar p p.1 := by
    simp only [insertVar, Finsupp.add_apply, Finsupp.single_eq_same]
    omega
  have least (p : Σ _ : σ, σ →₀ ℕ) (hp : p.2 ∈ monomialSupportTail e B p.1)
      (j : σ) (hj : 1 ≤ insertVar p j) : e p.1 ≤ e j := by
    by_cases h : j = p.1
    · rw [h]
    · apply (Finset.mem_filter.mp hp).2 j
      apply Finsupp.mem_support_iff.mpr
      simp only [insertVar, Finsupp.add_apply, Finsupp.single_eq_of_ne h, add_zero] at hj
      omega
  have recover (p : Σ _ : σ, σ →₀ ℕ) : insertVar p - Finsupp.single p.1 1 = p.2 :=
    add_tsub_cancel_right _ _
  symm
  change (ranks.sigma (monomialSupportTail e B)).card =
    (monomialSupportTail e (monomialColexSuccessors d B) i).card
  apply Finset.card_bij (fun p _ => insertVar p)
  · intro p hp
    obtain ⟨hr, ht⟩ := Finset.mem_sigma.mp hp
    have hm := (Finset.mem_filter.mp ht).1
    refine Finset.mem_filter.mpr ⟨mem_monomialColexSuccessors.mpr ⟨?_, ?_⟩, ?_⟩
    · simp only [insertVar, map_add, Finsupp.degree_single, hB p.2 hm]
    · intro j hj
      by_cases h : j = p.1
      · rw [h, recover]
        exact hm
      have hlt := lt_of_le_of_ne (least p ht j hj) (fun he => h (e.injective he).symm)
      have hpos : 1 ≤ p.2 j := by
        simpa only [insertVar, Finsupp.add_apply, Finsupp.single_eq_of_ne h, add_zero] using hj
      have hexchange :
          insertVar p - Finsupp.single j 1 = p.2 - Finsupp.single j 1 + Finsupp.single p.1 1 := by
        ext t
        by_cases htj : t = j
        · subst t
          simp only [insertVar, Finsupp.tsub_apply, Finsupp.add_apply,
            Finsupp.single_eq_of_ne h, Finsupp.single_eq_same, add_zero]
        · simp only [insertVar, Finsupp.tsub_apply, Finsupp.add_apply,
            Finsupp.single_eq_of_ne htj, tsub_zero]
      rw [hexchange]
      exact hstable hm hlt hpos
    · intro j hj
      have hpos := Finsupp.mem_support_iff.mp hj
      exact ((Finset.mem_filter.mp hr).2).trans (least p ht j (by omega))
  · intro p hp q hq he
    have hpq := least p (Finset.mem_sigma.mp hp).2 q.1 (he.symm ▸ positive q)
    have hqp := least q (Finset.mem_sigma.mp hq).2 p.1 (he ▸ positive p)
    have hi := e.injective (le_antisymm hpq hqp)
    have hm : p.2 = q.2 := by rw [← recover p, ← recover q, he, hi]
    exact Sigma.ext hi (heq_of_eq hm)
  · intro u hu
    obtain ⟨hs, ht⟩ := Finset.mem_filter.mp hu
    obtain ⟨hdeg, hpred⟩ := mem_monomialColexSuccessors.mp hs
    have hne : u.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      have hz := Finsupp.support_eq_empty.mp h
      simp only [hz, map_zero] at hdeg
      omega
    obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image u.support e hne
    have hjp : 1 ≤ u j := by
      have := Finsupp.mem_support_iff.mp hj
      omega
    let m := u - Finsupp.single j 1
    refine ⟨⟨j, m⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, ht j hj⟩
    · refine Finset.mem_filter.mpr ⟨hpred j hjp, fun t ht' => hmin t ?_⟩
      have hpos := Finsupp.mem_support_iff.mp ht'
      have hle := (show m ≤ u from tsub_le_self) t
      exact Finsupp.mem_support_iff.mpr fun hz =>
        hpos (Nat.eq_zero_of_le_zero (hz ▸ hle))
    · exact tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hjp)

#print axioms card_monomialSupportTail_le_of_colexInitial_aux
#print axioms card_monomialSuccessorTail_eq_sum_aux

end HodgeLean.Foundations.Library.Hilbert
