module

public import HodgeLean.Foundations.Library.Hilbert.HilbertData
public import HodgeLean.Foundations.Library.Hilbert.GotzmannInitialIdeal
import HodgeLean.Foundations.Library.Hilbert.TruncationMultiplication
import HodgeLean.Foundations.Library.Hilbert.GotzmannStableGapCancellation

@[expose] public section

noncomputable section
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Hilbert.GotzmannStableGap

/-- The degree-d slice generates all components from degree d onward.
Source: Standard graded truncation, as used in Caviglia and Sbarra, Zero-generic initial ideals, Theorem 2.7. -/
theorem degree_tail_of_bounded_generation_aux (n d : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hgen : I = Ideal.span {f | f ∈ I ∧ ∃ e ≤ d, f.IsHomogeneous e}) :
    ∀ e, d ≤ e →
      equationSpace n (Ideal.span {f | f ∈ I ∧ f.IsHomogeneous d}) e =
        equationSpace n I e := by
  intro e hde
  let T : Ideal (MvPolynomial (Fin (n + 1)) ℂ) :=
    Ideal.span {f | f ∈ I ∧ f.IsHomogeneous d}
  have hTI : T ≤ I := Ideal.span_le.mpr fun _ hf => hf.1
  have hTgen : T = Ideal.span {f | f ∈ T ∧ ∃ k ≤ d, f.IsHomogeneous k} := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      intro f hf
      exact Ideal.subset_span ⟨Ideal.subset_span hf, d, le_rfl, hf.2⟩
    · exact Ideal.span_le.mpr fun _ hf => hf.1
  let H := homogeneousSubmodule (Fin (n + 1)) ℂ
  have hslice : T.restrictScalars ℂ ⊓ H d = I.restrictScalars ℂ ⊓ H d := by
    apply le_antisymm
    · exact fun f hf => ⟨hTI hf.1, hf.2⟩
    · exact fun f hf => ⟨Ideal.subset_span hf, hf.2⟩
  have htail : T.restrictScalars ℂ ⊓ H e = I.restrictScalars ℂ ⊓ H e := by
    change T.restrictScalars ℂ ⊓ homogeneousSubmodule (Fin (n + 1)) ℂ e =
      I.restrictScalars ℂ ⊓ homogeneousSubmodule (Fin (n + 1)) ℂ e
    rw [bounded_equations_mul n d e T hde hTgen, bounded_equations_mul n d e I hde hgen]
    exact congrArg (H (e - d) * ·) hslice
  ext f
  change f.1 ∈ T ↔ f.1 ∈ I
  exact ⟨fun hf => hTI hf, fun hf => (htail.ge ⟨hf, f.2⟩).1⟩

/-- The degree-d stable divisors of an exponent are connected by single exchanges.
Source: Caviglia and Sbarra, Zero-generic initial ideals, proof of Theorem 2.7 (linear first syzygies). -/
theorem stable_degree_divisors_connected_aux (n d : ℕ)
    (S : Set (Fin (n + 1) →₀ ℕ))
    (hdegree : ∀ a ∈ S, Finsupp.degree a = d)
    (hstable : ∀ a ∈ S, ∀ i j : Fin (n + 1), i < j → 0 < a j →
      a - Finsupp.single j 1 + Finsupp.single i 1 ∈ S)
    (c a b : Fin (n + 1) →₀ ℕ)
    (ha : a ∈ S) (hb : b ∈ S) (hac : a ≤ c) (hbc : b ≤ c) :
    Relation.EqvGen
      (fun u v : Fin (n + 1) →₀ ℕ =>
        u ∈ S ∧ v ∈ S ∧ u ≤ c ∧ v ≤ c ∧ Finsupp.degree (u ⊔ v) ≤ d + 1)
      a b := by
  let E := fun u v : Fin (n + 1) →₀ ℕ =>
    u ∈ S ∧ v ∈ S ∧ u ≤ c ∧ v ≤ c ∧ Finsupp.degree (u ⊔ v) ≤ d + 1
  change Relation.EqvGen E a b
  have exchange (u v : Fin (n + 1) →₀ ℕ) (hu : u ∈ S) (huc : u ≤ c) (hvc : v ≤ c)
      (i j : Fin (n + 1)) (hij : i < j) (hi : u i < v i) (hj : v j < u j) :
      ∃ w ∈ S, w ≤ c ∧ E u w ∧ Finsupp.degree (w ⊔ v) < Finsupp.degree (u ⊔ v) := by
    let w := u - Finsupp.single j 1 + Finsupp.single i 1
    have hw : w ∈ S := hstable u hu i j hij (Nat.zero_le _ |>.trans_lt hj)
    have wi : w i = u i + 1 := by
      simp [w, Finsupp.tsub_apply, Finsupp.single_eq_of_ne (ne_of_lt hij)]
    have wj : w j = u j - 1 := by
      simp [w, Finsupp.tsub_apply, Finsupp.single_eq_of_ne (ne_of_gt hij)]
    have wother (k : Fin (n + 1)) (hki : k ≠ i) (hkj : k ≠ j) : w k = u k := by
      simp [w, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hki,
        Finsupp.single_eq_of_ne hkj]
    have hwi : w i ≤ v i := by omega
    have hrest (k : Fin (n + 1)) (hki : k ≠ i) : w k ≤ u k := by
      by_cases hkj : k = j
      · subst k
        rw [wj]
        exact Nat.sub_le _ _
      · exact (wother k hki hkj).le
    have hwc : w ≤ c := by
      intro k
      by_cases hki : k = i
      · subst k
        exact hwi.trans (hvc i)
      · exact (hrest k hki).trans (huc k)
    refine ⟨w, hw, hwc, ⟨hu, hw, huc, hwc, ?_⟩, ?_⟩
    · have hbound : u ⊔ w ≤ u + Finsupp.single i 1 := by
        apply sup_le
        · intro k
          change u k ≤ u k + Finsupp.single i 1 k
          exact Nat.le_add_right _ _
        · intro k
          change w k ≤ u k + Finsupp.single i 1 k
          by_cases hki : k = i
          · subst k
            rw [wi, Finsupp.single_eq_same]
          · exact (hrest k hki).trans (Nat.le_add_right _ _)
      simpa only [map_add, hdegree u hu, Finsupp.degree_single] using
        Finsupp.degree_mono hbound
    · apply Finsupp.degree_strictMono
      apply lt_of_le_not_ge
      · intro k
        rw [Finsupp.sup_apply, Finsupp.sup_apply]
        by_cases hki : k = i
        · subst k
          exact sup_le (hwi.trans le_sup_right) le_sup_right
        · exact sup_le ((hrest k hki).trans le_sup_left) le_sup_right
      · intro h
        have h' := h j
        rw [Finsupp.sup_apply, Finsupp.sup_apply, wj] at h'
        exact (not_lt_of_ge (le_sup_left.trans h'))
          (sup_lt_iff.mpr ⟨by omega, hj⟩)
  have deficit (u v : Fin (n + 1) →₀ ℕ) (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v) :
      ∃ i, u i < v i := by
    by_contra! h
    have hlt := Finsupp.degree_strictMono (lt_of_le_of_ne (show v ≤ u from h) hne.symm)
    rw [hdegree v hv, hdegree u hu] at hlt
    exact (lt_irrefl d) hlt
  induction hd : Finsupp.degree (a ⊔ b) using Nat.strong_induction_on generalizing a b with
  | ind k ih =>
    by_cases hab : a = b
    · subst b
      exact Relation.EqvGen.refl _
    obtain ⟨i, hi⟩ := deficit a b ha hb hab
    obtain ⟨j, hj⟩ := deficit b a hb ha (Ne.symm hab)
    rcases lt_trichotomy i j with hij | rfl | hji
    · obtain ⟨w, hw, hwc, hedge, hlt⟩ := exchange a b ha hac hbc i j hij hi hj
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hedge)
        (ih _ (hlt.trans_le hd.le) w b hw hb hwc hbc rfl)
    · exact False.elim ((lt_asymm hi) hj)
    · obtain ⟨w, hw, hwc, hedge, hlt⟩ := exchange b a hb hbc hac j i hji hj hi
      rw [sup_comm b a, hd] at hlt
      exact Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.rel _ _ hedge) (ih _ hlt w a hw ha hwc hac rfl))

/-- A degree-d generated ideal with a stable initial slice and no next-degree gap has a degree-d generated initial ideal.
Source: Caviglia and Sbarra, Zero-generic initial ideals, proof of Theorem 2.7 (Buchberger criterion). -/
theorem initialIdeal_eq_degree_span_of_stable_gap_aux (n d : ℕ)
    (m : MonomialOrder (Fin (n + 1)))
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hhom : I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ))
    (hgen : I = Ideal.span {f | f ∈ I ∧ f.IsHomogeneous d})
    (hstable : ∀ a : Fin (n + 1) →₀ ℕ,
      a.degree = d → monomial a (1 : ℂ) ∈ GotzmannInitialIdeal.initialIdeal m I →
      ∀ i j : Fin (n + 1), i < j → 0 < a j →
        monomial (a - Finsupp.single j 1 + Finsupp.single i 1) (1 : ℂ) ∈
          GotzmannInitialIdeal.initialIdeal m I) :
    let M := GotzmannInitialIdeal.initialIdeal m I
    let T := Ideal.span {f | f ∈ M ∧ f.IsHomogeneous d}
    equationSpace n T (d + 1) = equationSpace n M (d + 1) → M = T := by
  classical
  intro M T hgap
  let S : Set (Fin (n + 1) →₀ ℕ) :=
    {a | a.degree = d ∧ monomial a (1 : ℂ) ∈ M}
  let J : Ideal (MvPolynomial (Fin (n + 1)) ℂ) :=
    Ideal.span ((fun a : Fin (n + 1) →₀ ℕ => monomial a (1 : ℂ)) '' S)
  have hTM : T ≤ M := Ideal.span_le.mpr fun _ hf => hf.1
  have hmono (a : S) : monomial a.1 (1 : ℂ) ∈ T :=
    Ideal.subset_span ⟨a.2.2, isHomogeneous_monomial 1
      a.2.1⟩
  have hTJ : T ≤ J := by
    apply Ideal.span_le.mpr
    rintro f ⟨hfM, hf⟩
    have hterms : ∀ a ∈ f.support, monomial a (1 : ℂ) ∈ M := by
      intro a ha
      obtain ⟨b, hb, hba⟩ := mem_ideal_span_monomial_image.mp hfM a ha
      have hbM : monomial b (1 : ℂ) ∈ M := Ideal.subset_span ⟨b, hb, rfl⟩
      have h := M.mul_mem_left (monomial (a - b) (1 : ℂ)) hbM
      simpa only [monomial_mul_monomial, tsub_add_cancel_of_le hba, one_mul] using h
    rw [f.as_sum]
    apply Ideal.sum_mem
    intro a ha
    have hd : a.degree = d := by
      rw [Finsupp.degree_eq_weight_one]
      exact hf (mem_support_iff.mp ha)
    have h : monomial a (1 : ℂ) ∈ J := Ideal.subset_span ⟨a, ⟨hd, hterms a ha⟩, rfl⟩
    have hm := J.mul_mem_left (C (f.coeff a)) h
    simpa only [C_mul_monomial, mul_one] using hm
  have hlifts (a : S) : ∃ f ∈ I, f.IsHomogeneous a.1.degree ∧
      m.degree f = a.1 ∧ f.coeff a.1 = 1 := by
    obtain ⟨p, hpI, hph, hp0, hpa⟩ :=
      GotzmannInitialIdeal.exists_homogeneous_of_mem_initialIdeal_monomial m I hhom a.1 a.2.2
    have hc : p.coeff a.1 ≠ 0 := by
      rw [← hpa]
      exact m.coeff_degree_ne_zero_iff.mpr hp0
    let c := (p.coeff a.1)⁻¹
    have hc0 : c ≠ 0 := inv_ne_zero hc
    refine ⟨c • p, (I.restrictScalars ℂ).smul_mem c hpI,
      (homogeneousSubmodule _ _ _).smul_mem c hph, ?_, ?_⟩
    · rw [m.degree_smul_of_isRegular (IsRegular.of_ne_zero hc0), hpa]
    · rw [coeff_smul, smul_eq_mul, inv_mul_cancel₀ hc]
  choose g hgI hghom hlead hcoeff using hlifts
  let G := Ideal.span (Set.range g)
  have hspan (c : Fin (n + 1) →₀ ℕ) :
      GotzmannStableGapCancellation.liftProductsBelow n m S g c ≤ G.restrictScalars ℂ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, e, _, rfl⟩
    exact G.mul_mem_left _ (Ideal.subset_span ⟨a, rfl⟩)
  have hmem (p : MvPolynomial (Fin (n + 1)) ℂ) (hp : p ∈ I) (hp0 : p ≠ 0) :
      monomial (m.degree p) (1 : ℂ) ∈ M :=
    (GotzmannInitialIdeal.mem_initialIdeal_monomial_iff m I _).mpr ⟨p, hp, hp0, rfl⟩
  have hdivD (p : MvPolynomial (Fin (n + 1)) ℂ) (hp : p ∈ I)
      (hpd : p.IsHomogeneous d) (hp0 : p ≠ 0) :
      ∃ a : S, a.1 ≤ m.degree p := by
    have hd : (m.degree p).degree = d := by
      rw [Finsupp.degree_eq_weight_one]
      exact hpd (m.coeff_degree_ne_zero_iff.mpr hp0)
    exact ⟨⟨m.degree p, hd, hmem p hp hp0⟩, le_rfl⟩
  have hIG : I ≤ G := by
    nth_rw 1 [hgen]
    apply Ideal.span_le.mpr
    rintro p ⟨hp, hpd⟩
    let e : Fin (n + 1) →₀ ℕ := Finsupp.single 0 1
    have hlt : m.toSyn (m.degree p) < m.toSyn (m.degree p + e) := by
      apply m.toSyn_strictMono
      exact lt_of_le_of_ne le_self_add (by
        intro h
        have he := congrArg (fun a : Fin (n + 1) →₀ ℕ => a 0) h
        simp only [Finsupp.add_apply, e, Finsupp.single_eq_same, Nat.add_one] at he
        exact Nat.ne_of_lt (Nat.lt_succ_self _) he)
    exact hspan _ (GotzmannStableGapCancellation.bounded_slice_mem_lift_span
      n d m S g I hgI hghom hlead hcoeff hdivD p hp hpd _ hlt)
  have hdivSucc (p : MvPolynomial (Fin (n + 1)) ℂ) (hp : p ∈ I)
      (hpd : p.IsHomogeneous (d + 1)) (hp0 : p ≠ 0) :
      ∃ a : S, a.1 ≤ m.degree p := by
    have hd : (m.degree p).degree = d + 1 := by
      rw [Finsupp.degree_eq_weight_one]
      exact hpd (m.coeff_degree_ne_zero_iff.mpr hp0)
    let f : homogeneousSubmodule (Fin (n + 1)) ℂ (d + 1) :=
      ⟨monomial (m.degree p) 1, isHomogeneous_monomial 1 hd⟩
    have hfM : f ∈ equationSpace n M (d + 1) := hmem p hp hp0
    have hfT : f ∈ equationSpace n T (d + 1) := by
      rw [hgap]
      exact hfM
    have hfJ : monomial (m.degree p) (1 : ℂ) ∈ J := hTJ (show f.1 ∈ T from hfT)
    obtain ⟨a, ha, hal⟩ := mem_ideal_span_monomial_image.mp hfJ (m.degree p)
      (mem_support_iff.mpr (by simp [coeff_monomial]))
    exact ⟨⟨a, ha⟩, hal⟩
  have hedge (a b : S) (hc : (a.1 ⊔ b.1).degree ≤ d + 1) :
      monomial ((a.1 ⊔ b.1) - a.1) (1 : ℂ) * g a -
        monomial ((a.1 ⊔ b.1) - b.1) (1 : ℂ) * g b ∈
          GotzmannStableGapCancellation.liftProductsBelow n m S g (a.1 ⊔ b.1) := by
    by_cases hab : a = b
    · subst b
      rw [sub_self]
      exact Submodule.zero_mem _
    let c := a.1 ⊔ b.1
    have hcd : c.degree = d + 1 := by
      have hlt : d < c.degree := by
        by_contra! hn
        have ha : a.1 = c := eq_of_le_of_not_lt le_sup_left fun h =>
          (not_lt_of_ge (hn.trans_eq a.2.1.symm)) (Finsupp.degree_strictMono h)
        have hb : b.1 = c := eq_of_le_of_not_lt le_sup_right fun h =>
          (not_lt_of_ge (hn.trans_eq b.2.1.symm)) (Finsupp.degree_strictMono h)
        exact hab (Subtype.ext (ha.trans hb.symm))
      exact le_antisymm hc hlt
    let P := fun x : S => monomial (c - x.1) (1 : ℂ) * g x
    have hdata (x : S) (hx : x.1 ≤ c) :
        (P x).IsHomogeneous (d + 1) ∧ m.degree (P x) = c ∧ (P x).coeff c = 1 := by
      have he : c - x.1 + x.1 = c := tsub_add_cancel_of_le hx
      have hg0 : g x ≠ 0 := fun hz => one_ne_zero ((hcoeff x).symm.trans (by simp [hz]))
      have hm0 : monomial (c - x.1) (1 : ℂ) ≠ 0 :=
        monomial_eq_zero.not.mpr one_ne_zero
      refine ⟨?_, ?_, ?_⟩
      · have hh := (isHomogeneous_monomial (1 : ℂ) (rfl :
          (c - x.1).degree = (c - x.1).degree)).mul (hghom x)
        rwa [← map_add, he, hcd] at hh
      · dsimp only [P]
        rw [m.degree_mul hm0 hg0, m.degree_monomial, if_neg one_ne_zero, hlead, he]
      · calc
          (P x).coeff c = (P x).coeff (c - x.1 + x.1) := congrArg (P x).coeff he.symm
          _ = 1 := by
            dsimp only [P]
            rw [coeff_monomial_mul, hcoeff, one_mul]
    obtain ⟨haH, haD, haC⟩ := hdata a le_sup_left
    obtain ⟨hbH, hbD, hbC⟩ := hdata b le_sup_right
    change P a - P b ∈ GotzmannStableGapCancellation.liftProductsBelow n m S g c
    by_cases hz : P a - P b = 0
    · rw [hz]
      exact Submodule.zero_mem _
    have hlt : m.toSyn (m.degree (P a - P b)) < m.toSyn c := by
      apply lt_of_le_of_ne
      · exact m.degree_sub_le.trans (sup_le (congrArg m.toSyn haD).le
          (congrArg m.toSyn hbD).le)
      · intro he
        have hd := m.toSyn.injective he
        exact (m.coeff_degree_ne_zero_iff.mpr hz) (by rw [hd, coeff_sub, haC, hbC, sub_self])
    exact GotzmannStableGapCancellation.bounded_slice_mem_lift_span n (d + 1)
      m S g I hgI hghom hlead hcoeff hdivSucc _
      (I.sub_mem (I.mul_mem_left _ (hgI a)) (I.mul_mem_left _ (hgI b)))
      (haH.sub hbH) c hlt
  have hcancel (c : Fin (n + 1) →₀ ℕ) (a b : S) (ha : a.1 ≤ c) (hb : b.1 ≤ c) :
      monomial (c - a.1) (1 : ℂ) * g a - monomial (c - b.1) (1 : ℂ) * g b ∈
        GotzmannStableGapCancellation.liftProductsBelow n m S g c :=
    GotzmannStableGapCancellation.exchange_cancellation_mem_lift_span n d m S g hedge c a b
      (stable_degree_divisors_connected_aux n d S (fun _ hx => hx.1)
        (fun x hx i j hij hj => ⟨by
          have hle : Finsupp.single j 1 ≤ x := Finsupp.single_le_iff.mpr hj
          have he := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
          rw [map_add, Finsupp.degree_single, hx.1] at he
          rw [map_add, Finsupp.degree_single]
          exact he, hstable x hx.1 hx.2 i j hij hj⟩)
        c a.1 b.1 a.2 b.2 ha hb)
  apply le_antisymm _ hTM
  apply Ideal.span_le.mpr
  rintro _ ⟨c, ⟨p, hp, hp0, hpc⟩, rfl⟩
  rw [← hpc]
  obtain ⟨a, ha⟩ := GotzmannStableGapCancellation.leading_divisor_of_lift_cancellation
    n m S g hlead hcoeff hcancel p (hIG hp) hp0
  have hm := T.mul_mem_left (monomial (m.degree p - a.1) (1 : ℂ)) (hmono a)
  rw [monomial_mul_monomial, tsub_add_cancel_of_le ha, one_mul] at hm
  exact hm

#print axioms degree_tail_of_bounded_generation_aux
#print axioms stable_degree_divisors_connected_aux
#print axioms initialIdeal_eq_degree_span_of_stable_gap_aux

end HodgeLean.Foundations.Library.Hilbert.GotzmannStableGap
