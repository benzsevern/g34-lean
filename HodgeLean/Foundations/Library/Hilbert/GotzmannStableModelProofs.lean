module

public import HodgeLean.Foundations.Library.Hilbert.GotzmannStableModelDefs
public import HodgeLean.Foundations.Library.Hilbert.GotzmannInitialIdeal
public import HodgeLean.Foundations.Library.Hilbert.GotzmannSupportComparisonDefs

import HodgeLean.Foundations.Library.Hilbert.GotzmannCrystallizationProofs
import HodgeLean.Foundations.Library.Hilbert.GotzmannGenericInitialProofs
import HodgeLean.Foundations.Library.Hilbert.GotzmannMacaulayProofs
import HodgeLean.Foundations.Library.Hilbert.GotzmannStableGap
import HodgeLean.Foundations.Library.Hilbert.HomogeneousCoordinateTransport

@[expose] public section

noncomputable section
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Hilbert

/-- At maximal growth the crystallization argument gives a strongly stable initial
ideal with the original Hilbert function and generation bound.
Source: M. Green, Generic Initial Ideals, Six Lectures on Commutative Algebra (1998),
Theorem 1.27 and Corollary 2.28; GotzmannCrystallizationProofs in this library. -/
theorem exists_strongly_stable_initialModel_of_gotzmann_growth_aux (n d s : ℕ)
    (a : Fin s → ℕ) (ha : Antitone a) (hs : s ≤ d) (hd : 0 < d)
    (J : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hhom : J.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ))
    (hgen : J = Ideal.span {f | f ∈ J ∧ ∃ t ≤ d, f.IsHomogeneous t})
    (hstart : quotientHilbertFunction n J d = gotzmannExpansionValue a d)
    (hnext : quotientHilbertFunction n J (d + 1) = gotzmannExpansionValue a (d + 1)) :
    ∃ g : MvPolynomial (Fin (n + 1)) ℂ ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ,
      (∀ t f, f.IsHomogeneous t → (g f).IsHomogeneous t) ∧
      let M := GotzmannInitialIdeal.initialIdeal MonomialOrder.lex (J.map g.toRingHom)
      (∀ m : Fin (n + 1) →₀ ℕ, monomial m (1 : ℂ) ∈ M →
        ∀ i j : Fin (n + 1), i < j → 0 < m j →
          monomial (m - Finsupp.single j 1 + Finsupp.single i 1) (1 : ℂ) ∈ M) ∧
      M = Ideal.span {f | f ∈ M ∧ ∃ t ≤ d, f.IsHomogeneous t} ∧
      ∀ q, quotientHilbertFunction n M q = quotientHilbertFunction n J q := by
  let m : MonomialOrder (Fin (n + 1)) := MonomialOrder.lex
  have horder (i j : Fin (n + 1)) (hij : i < j) :
      m.toSyn (Finsupp.single j 1) < m.toSyn (Finsupp.single i 1) := by
    change toLex (Finsupp.single j (1 : ℕ)) < toLex (Finsupp.single i 1)
    refine ⟨i, ?_, ?_⟩
    · intro k hk
      change (Finsupp.single j (1 : ℕ)) k = (Finsupp.single i 1) k
      simp only [Finsupp.single_eq_of_ne (ne_of_lt (hk.trans hij)),
        Finsupp.single_eq_of_ne (ne_of_lt hk)]
    · change (Finsupp.single j (1 : ℕ)) i < (Finsupp.single i 1) i
      simp only [Finsupp.single_eq_of_ne (ne_of_lt hij), Finsupp.single_eq_same, zero_lt_one]
  obtain ⟨g, hg, hstable⟩ :=
    GotzmannGenericInitial.exists_homogeneous_coordinates_with_strongly_stable_initialIdeal
      m horder J hhom
  let I := J.map g.toRingHom
  let H := homogeneousSubmodule (Fin (n + 1)) ℂ
  have hIhom : I.IsHomogeneous H :=
    homogeneous_ideal_map_homogeneous g.toAlgHom (fun e f hf => (hg e f hf).1) J hhom
  have hIgen : I = Ideal.span {f | f ∈ I ∧ ∃ e ≤ d, f.IsHomogeneous e} := by
    calc
      I = Ideal.span (g.toRingHom '' {f | f ∈ J ∧ ∃ e ≤ d, f.IsHomogeneous e}) := by
        rw [← Ideal.map_span, ← hgen]
      _ = _ := by
        congr 1
        ext f
        constructor
        · rintro ⟨p, ⟨hp, e, hed, he⟩, rfl⟩
          exact ⟨Ideal.mem_map_of_mem _ hp, e, hed, (hg e p he).1⟩
        · rintro ⟨hf, e, hed, he⟩
          obtain ⟨p, hp, hpf⟩ :=
            (Ideal.mem_map_iff_of_surjective g.toRingHom g.surjective).mp hf
          change g p = f at hpf
          refine ⟨p, ⟨hp, e, hed, ?_⟩, hpf⟩
          rw [← g.symm_apply_apply p, hpf]
          exact (hg e f he).2
  let K : Ideal (MvPolynomial (Fin (n + 1)) ℂ) :=
    Ideal.span {f | f ∈ I ∧ f.IsHomogeneous d}
  have hKI : K ≤ I := Ideal.span_le.mpr fun _ hf => hf.1
  have hKhom : K.IsHomogeneous H :=
    Ideal.homogeneous_span H _ (fun f hf => ⟨d, hf.2⟩)
  have hKgen : K = Ideal.span {f | f ∈ K ∧ f.IsHomogeneous d} :=
    le_antisymm (Ideal.span_le.mpr fun _ hf => Ideal.subset_span ⟨Ideal.subset_span hf, hf.2⟩)
      (Ideal.span_le.mpr fun _ hf => hf.1)
  let M := GotzmannInitialIdeal.initialIdeal m I
  let T : Ideal (MvPolynomial (Fin (n + 1)) ℂ) :=
    Ideal.span {f | f ∈ M ∧ ∃ t ≤ d, f.IsHomogeneous t}
  have hHilbert (q : ℕ) : quotientHilbertFunction n M q = quotientHilbertFunction n J q :=
    (GotzmannInitialIdeal.initialIdeal_degree_quotient_finrank m I hIhom q).trans
      (homogeneous_map_hilbertFunction g hg J q)
  refine ⟨g, fun t f hf => (hg t f hf).1, hstable, ?_, hHilbert⟩
  obtain ⟨hThom, hTd⟩ := homogeneous_span_le_degree_data_aux n d M
  have hTstart : quotientHilbertFunction n T d = gotzmannExpansionValue a d := by
    change Module.finrank ℂ (_ ⧸ equationSpace n T d) = _
    rw [show equationSpace n T d = equationSpace n M d from hTd]
    exact (hHilbert d).trans hstart
  have hTM : T ≤ M := Ideal.span_le.mpr fun _ hf => hf.1
  have hupper :=
    quotientHilbertFunction_le_succ_of_gotzmann_expansion_aux n d s a ha hs hd T hThom hTstart
  have hMnext := (hHilbert (d + 1)).trans hnext
  have hgap := GotzmannCrystallizationProofs.equationSpace_eq_of_quotientHilbertFunction_eq
    n (d + 1) T M hTM
    (le_antisymm (hupper.trans_eq hMnext.symm)
      (quotientHilbertFunction_antitone_aux n (d + 1) T M hTM))
  let N := GotzmannInitialIdeal.initialIdeal m K
  have hNM : N ≤ M := Ideal.span_le.mpr (by
    rintro _ ⟨a, ⟨f, hf, hn, hd⟩, rfl⟩
    exact Ideal.subset_span ⟨a, ⟨f, hKI hf, hn, hd⟩, rfl⟩)
  have htail (e : ℕ) (he : d ≤ e) : equationSpace n N e = equationSpace n M e := by
    apply GotzmannCrystallizationProofs.equationSpace_eq_of_quotientHilbertFunction_eq n e N M hNM
    calc
      quotientHilbertFunction n N e = quotientHilbertFunction n K e :=
        GotzmannInitialIdeal.initialIdeal_degree_quotient_finrank m K hKhom e
      _ = quotientHilbertFunction n I e := by
        change Module.finrank ℂ (_ ⧸ equationSpace n K e) =
          Module.finrank ℂ (_ ⧸ equationSpace n I e)
        rw [GotzmannStableGap.degree_tail_of_bounded_generation n d I hIgen e he]
      _ = quotientHilbertFunction n M e :=
        (GotzmannInitialIdeal.initialIdeal_degree_quotient_finrank m I hIhom e).symm
  have hNstable (a : Fin (n + 1) →₀ ℕ) (ha : a.degree = d)
      (ham : monomial a (1 : ℂ) ∈ N) (i j : Fin (n + 1)) (hij : i < j) (hj : 0 < a j) :
      monomial (a - Finsupp.single j 1 + Finsupp.single i 1) (1 : ℂ) ∈ N := by
    let b := a - Finsupp.single j 1 + Finsupp.single i 1
    have hle : Finsupp.single j 1 ≤ a := Finsupp.single_le_iff.mpr hj
    have hb : b.degree = d := by
      have hsum : a - Finsupp.single j 1 + Finsupp.single j 1 = a :=
        tsub_add_cancel_of_le hle
      have he := congrArg Finsupp.degree hsum
      simp only [map_add, Finsupp.degree_single, ha] at he
      simpa only [b, map_add, Finsupp.degree_single] using he
    let f : H d := ⟨monomial b 1, isHomogeneous_monomial 1 hb⟩
    have hf : f ∈ equationSpace n M d := hstable a (hNM ham) i j hij hj
    rw [← htail d le_rfl] at hf
    exact hf
  let U : Ideal (MvPolynomial (Fin (n + 1)) ℂ) :=
    Ideal.span {f | f ∈ N ∧ f.IsHomogeneous d}
  have hTU : equationSpace n T (d + 1) = equationSpace n U (d + 1) := by
    have hTgen : T = Ideal.span {f | f ∈ T ∧ ∃ e ≤ d, f.IsHomogeneous e} :=
      le_antisymm (Ideal.span_le.mpr fun _ hf => Ideal.subset_span ⟨Ideal.subset_span hf, hf.2⟩)
        (Ideal.span_le.mpr fun _ hf => hf.1)
    have hsets : {f | f ∈ T ∧ f.IsHomogeneous d} = {f | f ∈ N ∧ f.IsHomogeneous d} := by
      ext f
      constructor
      · rintro ⟨hf, hd⟩
        have hm : (⟨f, hd⟩ : H d) ∈ equationSpace n M d := hTM hf
        rw [← htail d le_rfl] at hm
        exact ⟨hm, hd⟩
      · rintro ⟨hf, hd⟩
        exact ⟨Ideal.subset_span ⟨hNM hf, d, le_rfl, hd⟩, hd⟩
    rw [← GotzmannStableGap.degree_tail_of_bounded_generation n d T hTgen
      (d + 1) (Nat.le_succ d), hsets]
  have hNU : N = U :=
    GotzmannStableGap.initialIdeal_eq_degree_span_of_stable_gap n d m K hKhom hKgen hNstable
      (hTU.symm.trans (hgap.trans (htail (d + 1) (Nat.le_succ d)).symm))
  have hNT : N ≤ T := by
    rw [hNU]
    exact Ideal.span_le.mpr fun _ hf => Ideal.subset_span ⟨hNM hf.1, d, le_rfl, hf.2⟩
  change M = T
  refine le_antisymm ((GotzmannInitialIdeal.initialIdeal_data m I).2.le.trans
    (Ideal.span_le.mpr ?_)) hTM
  rintro _ ⟨ham, a, rfl⟩
  by_cases had : a.degree ≤ d
  · exact Ideal.subset_span ⟨ham, a.degree, had, isHomogeneous_monomial 1 rfl⟩
  · have hf : (⟨monomial a 1, isHomogeneous_monomial 1 rfl⟩ : H a.degree) ∈
        equationSpace n M a.degree := ham
    rw [← htail a.degree (le_of_not_ge had)] at hf
    exact hNT hf

/-- The standard slice of a bounded, strongly stable initial ideal counts the
quotient, is downward stable for reversed ranks, and gives the next slice by successors.
Source: GotzmannInitialIdeal.initialIdeal_degree_quotient_basis_aux and
GotzmannCrystallizationProofs.homogeneous_span_eq_monomial_span in this library. -/
theorem standardMonomialSlice_data_of_stable_initialIdeal_aux (n d q : ℕ) (hq : d ≤ q)
    (e : Fin (n + 1) ≃ Fin (Fintype.card (Fin (n + 1))))
    (hrev : ∀ i j, e i < e j → j < i)
    (m : MonomialOrder (Fin (n + 1)))
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ))
    (hstable : let M := GotzmannInitialIdeal.initialIdeal m I
      ∀ u : Fin (n + 1) →₀ ℕ, monomial u (1 : ℂ) ∈ M →
        ∀ i j : Fin (n + 1), i < j → 0 < u j →
          monomial (u - Finsupp.single j 1 + Finsupp.single i 1) (1 : ℂ) ∈ M)
    (hgen : let M := GotzmannInitialIdeal.initialIdeal m I
      M = Ideal.span {f | f ∈ M ∧ ∃ t ≤ d, f.IsHomogeneous t}) :
    let M := GotzmannInitialIdeal.initialIdeal m I
    let B := standardMonomialSlice M q
    (∀ u ∈ B, u.degree = q) ∧
      B.card = quotientHilbertFunction n M q ∧
      IsMonomialDownwardStable e B ∧
      standardMonomialSlice M (q + 1) = monomialColexSuccessors q B := by
  classical
  let M := GotzmannInitialIdeal.initialIdeal m I
  let B := standardMonomialSlice M q
  have memSlice (r : ℕ) (u : Fin (n + 1) →₀ ℕ) :
      u ∈ standardMonomialSlice M r ↔ u.degree = r ∧ monomial u (1 : ℂ) ∉ M := by
    rw [standardMonomialSlice, Finset.mem_filter, monomialDegreeSlice,
      Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have deleteDegree (u : Fin (n + 1) →₀ ℕ) (i : Fin (n + 1)) (hi : 1 ≤ u i) :
      (u - Finsupp.single i 1).degree + 1 = u.degree := by
    have h := congrArg Finsupp.degree
      (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi))
    simpa only [map_add, Finsupp.degree_single] using h
  change (∀ u ∈ B, u.degree = q) ∧ B.card = quotientHilbertFunction n M q ∧
    IsMonomialDownwardStable e B ∧
    standardMonomialSlice M (q + 1) = monomialColexSuccessors q B
  refine ⟨fun u hu => ((memSlice q u).mp hu).1, ?_, ?_, ?_⟩
  · obtain ⟨basis, _⟩ := GotzmannInitialIdeal.initialIdeal_degree_quotient_basis_aux m I hI q
    let S : Set (Fin (n + 1) →₀ ℕ) := {u | u.degree = q ∧ monomial u (1 : ℂ) ∉ M}
    let equiv : ↥B ≃ S :=
      { toFun := fun u => ⟨u, (memSlice q u).mp u.property⟩
        invFun := fun u => ⟨u, (memSlice q u).mpr u.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    calc
      B.card = Nat.card (↥B) := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      _ = Nat.card S := Nat.card_congr equiv
      _ = quotientHilbertFunction n I q := (Module.finrank_eq_nat_card_basis basis).symm
      _ = quotientHilbertFunction n M q :=
        (GotzmannInitialIdeal.initialIdeal_degree_quotient_finrank m I hI q).symm
  · intro u hu i j hij hj
    let v := u - Finsupp.single j 1 + Finsupp.single i 1
    have huData := (memSlice q u).mp hu
    apply (memSlice q v).mpr
    refine ⟨?_, ?_⟩
    · simpa only [v, map_add, Finsupp.degree_single, huData.1] using deleteDegree u j hj
    · intro hv
      have hvi : 0 < v i := by
        simp only [v, Finsupp.add_apply, Finsupp.single_eq_same]
        omega
      have hback := hstable v hv j i (hrev i j hij) hvi
      apply huData.2
      simpa only [v, add_tsub_cancel_right,
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hj)] using hback
  · have hmono : M = Ideal.span ((fun u : Fin (n + 1) →₀ ℕ => monomial u (1 : ℂ)) ''
        {u | monomial u (1 : ℂ) ∈ M}) := by
      refine (GotzmannInitialIdeal.initialIdeal_data m I).2.trans (congrArg Ideal.span ?_)
      ext f
      constructor
      · rintro ⟨hf, u, rfl⟩
        exact ⟨u, hf, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨hu, u, rfl⟩
    let G : Set (Fin (n + 1) →₀ ℕ) := {u | monomial u (1 : ℂ) ∈ M ∧ u.degree ≤ d}
    have hspan : M = Ideal.span ((fun u => monomial u (1 : ℂ)) '' G) :=
      hgen.trans (GotzmannCrystallizationProofs.homogeneous_span_eq_monomial_span M hmono d)
    ext u
    rw [memSlice, mem_monomialColexSuccessors]
    constructor
    · rintro ⟨hu, hnot⟩
      refine ⟨hu, fun i hi => (memSlice q _).mpr ⟨by have := deleteDegree u i hi; omega, ?_⟩⟩
      intro hp
      apply hnot
      simpa only [monomial_mul_monomial, mul_one, add_comm (Finsupp.single i 1),
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)] using
        Ideal.mul_mem_left M (monomial (Finsupp.single i 1) (1 : ℂ)) hp
    · rintro ⟨hu, hp⟩
      refine ⟨hu, fun hm => ?_⟩
      have hus : u ∈ (monomial u (1 : ℂ)).support := by
        rw [support_monomial, if_neg one_ne_zero]
        exact Finset.mem_singleton_self _
      have hm' := hspan.le hm
      obtain ⟨b, hb, hbu⟩ := mem_ideal_span_monomial_image.mp hm' u hus
      have hbd : b.degree ≤ q := hb.2.trans hq
      have hex : ∃ i, b i < u i := by
        by_contra hn
        have heq : b = u := le_antisymm hbu
          (fun i => le_of_not_gt fun hi => hn ⟨i, hi⟩)
        rw [heq, hu] at hbd
        omega
      obtain ⟨i, hi⟩ := hex
      have hiu : 1 ≤ u i := by omega
      have hpred : b ≤ u - Finsupp.single i 1 := by
        intro j
        by_cases hji : j = i
        · subst j
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
          omega
        · simpa only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hji, tsub_zero]
            using hbu j
      apply ((memSlice q _).mp (hp i hiu)).2
      rw [hspan]
      apply mem_ideal_span_monomial_image.mpr
      intro c hc
      rw [support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hc
      exact ⟨b, hb, hc ▸ hpred⟩

/-- A colex initial slice is downward stable, and its successor slice is colex initial.
Source: Clements and Lindström, A generalization of a combinatorial theorem of Macaulay,
J. Combinatorial Theory 7 (1969), 230–238, the segment and upper-shadow operators. -/
theorem monomialColexInitial_stable_succ_aux {σ : Type*} [Fintype σ]
    (e : σ ≃ Fin (Fintype.card σ)) (q : ℕ) (L : Finset (σ →₀ ℕ))
    (hdeg : ∀ u ∈ L, u.degree = q) (hinit : IsMonomialColexInitial e q L) :
    IsMonomialDownwardStable e L ∧
      IsMonomialColexInitial e (q + 1) (monomialColexSuccessors q L) := by
  classical
  have deleteDegree (u : σ →₀ ℕ) (i : σ) (hi : 1 ≤ u i) :
      (u - Finsupp.single i 1).degree + 1 = u.degree := by
    have h := congrArg Finsupp.degree
      (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi))
    simpa only [map_add, Finsupp.degree_single] using h
  have deleteOther (u : σ →₀ ℕ) {i j : σ} (hij : i ≠ j) :
      (u - Finsupp.single i 1 : σ →₀ ℕ) j = u j := by
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hij.symm, tsub_zero]
  have deleteSelf (u : σ →₀ ℕ) (i : σ) :
      (u - Finsupp.single i 1 : σ →₀ ℕ) i = u i - 1 := by
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
  constructor
  · intro u hu i j hij hj
    apply hinit u hu
    · simpa only [map_add, Finsupp.degree_single, hdeg u hu] using deleteDegree u j hj
    · refine ⟨j, ?_, fun k hjk => ?_⟩
      · simp only [Finsupp.add_apply, deleteSelf, Finsupp.single_eq_of_ne
          (fun heq => (ne_of_lt hij) (congrArg e heq.symm)), add_zero]
        omega
      · have hjk' : j ≠ k := fun heq => (ne_of_lt hjk) (congrArg e heq)
        have hik' : i ≠ k := fun heq => (ne_of_lt (hij.trans hjk)) (congrArg e heq)
        simp only [Finsupp.add_apply, deleteOther u hjk', Finsupp.single_eq_of_ne hik'.symm,
          add_zero]
  · intro v hv u hu
    rintro ⟨i, hi, habove⟩
    obtain ⟨hvdeg, hvpred⟩ := mem_monomialColexSuccessors.mp hv
    apply mem_monomialColexSuccessors.mpr
    refine ⟨hu, fun j hj => ?_⟩
    let p := u - Finsupp.single j 1
    have hp : p.degree = q := Nat.add_right_cancel ((deleteDegree u j hj).trans hu)
    have hvi : 1 ≤ v i := by omega
    have insertComparison (k l : σ) (hk : 1 ≤ v k)
        (hlt : p l < (v - Finsupp.single k 1 : σ →₀ ℕ) l)
        (heq : ∀ t, e l < e t → p t = (v - Finsupp.single k 1 : σ →₀ ℕ) t) : p ∈ L :=
      hinit _ (hvpred k hk) p hp ⟨l, hlt, heq⟩
    have greaterNe {a b : σ} (h : e a < e b) : a ≠ b :=
      fun heq => (ne_of_lt h) (congrArg e heq)
    rcases lt_trichotomy (e i) (e j) with hij | hij | hji
    · apply insertComparison i j hvi
      · rw [show p j = u j - 1 from deleteSelf u j, deleteOther v (greaterNe hij)]
        have h := habove j hij
        omega
      · intro t hjt
        rw [show p t = u t from deleteOther u (greaterNe hjt),
          deleteOther v (greaterNe (hij.trans hjt))]
        exact habove t (hij.trans hjt)
    · have heq := e.injective hij
      subst j
      apply insertComparison i i hvi
      · change (u - Finsupp.single i 1 : σ →₀ ℕ) i < _
        rw [deleteSelf, deleteSelf]
        omega
      · intro t hit
        change (u - Finsupp.single i 1 : σ →₀ ℕ) t = _
        rw [deleteOther u (greaterNe hit), deleteOther v (greaterNe hit)]
        exact habove t hit
    · by_cases hbelow : ∃ k, e k < e i ∧ 1 ≤ v k
      · obtain ⟨k, hki, hk⟩ := hbelow
        apply insertComparison k i hk
        · change (u - Finsupp.single j 1 : σ →₀ ℕ) i < _
          rw [deleteOther u (greaterNe hji), deleteOther v (greaterNe hki)]
          exact hi
        · intro t hit
          change (u - Finsupp.single j 1 : σ →₀ ℕ) t = _
          rw [deleteOther u (greaterNe (hji.trans hit)),
            deleteOther v (greaterNe (hki.trans hit))]
          exact habove t hit
      · have hpAt : p i = u i := deleteOther u (greaterNe hji)
        have hhigh (t : σ) (hit : e i < e t) : p t = (v - Finsupp.single i 1 : σ →₀ ℕ) t := by
          change (u - Finsupp.single j 1 : σ →₀ ℕ) t = _
          rw [deleteOther u (greaterNe (hji.trans hit)), deleteOther v (greaterNe hit)]
          exact habove t hit
        by_cases hstrict : u i < v i - 1
        · exact insertComparison i i hvi (by rw [hpAt, deleteSelf]; exact hstrict) hhigh
        · -- Deleting at the pivot erases the strict comparison. The remaining
          -- exponents of the predecessor of `v` lie higher, so compare pointwise.
          let r := v - Finsupp.single i 1
          have hr : r ∈ L := hvpred i hvi
          have hle : r ≤ p := by
            intro t
            rcases lt_trichotomy (e i) (e t) with hit | hit | hti
            · exact (hhigh t hit).symm.le
            · have heq := e.injective hit
              subst t
              change (v - Finsupp.single i 1 : σ →₀ ℕ) i ≤ p i
              rw [deleteSelf, hpAt]
              exact le_of_not_gt hstrict
            · have hz : v t = 0 := by
                by_contra hn
                exact hbelow ⟨t, hti, by omega⟩
              change (v - Finsupp.single i 1 : σ →₀ ℕ) t ≤ p t
              rw [deleteOther v (greaterNe hti).symm, hz]
              exact Nat.zero_le _
          have heq : r = p := by
            by_contra hne
            have hlt := Finsupp.degree_strictMono (lt_of_le_of_ne hle hne)
            rw [hdeg r hr, hp] at hlt
            exact (lt_irrefl q) hlt
          change p ∈ L
          rw [← heq]
          exact hr

#print axioms exists_strongly_stable_initialModel_of_gotzmann_growth_aux
#print axioms standardMonomialSlice_data_of_stable_initialIdeal_aux
#print axioms monomialColexInitial_stable_succ_aux

end HodgeLean.Foundations.Library.Hilbert
