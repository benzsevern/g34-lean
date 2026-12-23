/-
This file contains code copied or adapted from the upstream work named below. The code has been modified.

Upstream project: fermats-last-theorem, https://github.com/anthropics/fermats-last-theorem
Commit: 6e837e75355538c7f80bab5b956861e86c4eacc2
File: Theorems/Thm_CerednikDrinfeld_QM_isFinite_endKerStr_act_and_finrank_eq_natAbs_sq.lean
  Copyright 2026 Anthropic, PBC (project NOTICE; the file itself has no copyright line)
Licence: Apache License, Version 2.0 (see the file LICENSE).
-/
module

public import HodgeLean.Foundations.Library.Families.WeilModuliW2Defs
public import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_exists_polynomial_eval_eq_endDegree_zpow_mul_of_abelianSchemePropertyBundle
public import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_endDegree_nsmul_idPoint_eq_pow
public import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_endDegree_schemeHomOverComp_eq_mul_of_ne_zero
public import HodgeLean.Ported.FLT.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_isFinite_endKerStr_and_endDegree_ne_zero_of_hom_of_schemeHomOverComp_eq_nsmul
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

@[expose] public section

/-! # U2 (W2-A2), degree step: the degree of `act y` is bounded independently of the action, the body

Proof of `WeilModuli.weilAction_exists_endDegree_le` (`WeilModuliU2Degree.lean`). It replaces the reduced-norm degree
count of FLT's QM node `CerednikDrinfeld.QM.isFinite_endKerStr_act_and_finrank_eq_natAbs_sq`
(anthropics/fermats-last-theorem at 6e837e75) by a bound, which is all the quasi-compactness argument needs.

Argument. `O` has a finite `ℤ`-basis, so `y` is a root of a nonzero `p : ℤ[X]`. For an integer `n` with `p(-n) ≠ 0`,
dividing `p - p(-n)` by `X + n` gives `w : O` with `(n + y) * w = p(-n)²`; the degree of a factor of `[M]` (`M ≠ 0`)
is at most `deg [M] = M^(2g)` (FLT's degree statements, ported). FLT's degree polynomial `P` (`natDegree P ≤ 2g`,
`P(n) = deg(n + act y)`) is then bounded at `2g + 1` integer nodes, so its value `P(0) = deg(act y)` is bounded
through Lagrange interpolation by a constant depending only on `p`, `g` and the nodes. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open CerednikDrinfeld.QM
open HodgeLean.Foundations.Library.Families.WeilModuli

namespace HodgeLean.Foundations.Library.Families.WeilModuliU2DegreeProofs

/-! ## The action as points of the group law -/

section Action

variable {O : Type} [CommRing O] {S : Type} [CommRing S] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of S)}
  {L : RelativeGroupLaw S f}

/-- U2 step: the endomorphism `act x` of a Weil action, as a point of `A` over itself.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, Thm.
`RelativeGroupLaw.exists_polynomial_eval_eq_endDegree_zpow_mul_of_abelianSchemePropertyBundle` (its endomorphisms are
points `SchemeHomOver f f`; checked against source). -/
def actPt (W : WeilAction O f L) (x : O) : SchemeHomOver f f :=
  ⟨W.act x, W.act_over x⟩

/-- U2 step: pushing a point along `act x` is composing it with the point `actPt W x`.
Source: FLT (2026) at 6e837e75, Def. `CerednikDrinfeld.QM.pushPt` and Def. `NeronModelInfra.schemeHomOverComp`
(checked against source). -/
theorem pushPt_act_eq (W : WeilAction O f L) (x : O) {T : Scheme.{0}} {t : T ⟶ Spec (CommRingCat.of S)}
    (P : SchemeHomOver t f) :
    pushPt (W.act x) (W.act_over x) P = NeronModelInfra.schemeHomOverComp P (actPt W x) :=
  Subtype.ext rfl

/-- U2 step: `actPt W x` respects the group law.
Source: FLT (2026) at 6e837e75, Def. `CerednikDrinfeld.QM.LatticeAction`, field `act_hom` (checked against source),
for W2-D's `WeilAction`. -/
theorem actPt_hom (W : WeilAction O f L) (x : O) {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of S))
    (P Q : SchemeHomOver t f) :
    NeronModelInfra.schemeHomOverComp (L.mul t P Q) (actPt W x) =
      L.mul t (NeronModelInfra.schemeHomOverComp P (actPt W x))
        (NeronModelInfra.schemeHomOverComp Q (actPt W x)) := by
  rw [← pushPt_act_eq, ← pushPt_act_eq, ← pushPt_act_eq]
  exact W.act_hom x t P Q

/-- U2 step: the identity point respects the group law.
Source: FLT (2026) at 6e837e75, Def. `RelativeGroupLaw.idPoint` and Def. `NeronModelInfra.schemeHomOverComp`
(checked against source). -/
theorem idPoint_hom {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of S)) (P Q : SchemeHomOver t f) :
    NeronModelInfra.schemeHomOverComp (L.mul t P Q) (RelativeGroupLaw.idPoint (f := f)) =
      L.mul t (NeronModelInfra.schemeHomOverComp P (RelativeGroupLaw.idPoint (f := f)))
        (NeronModelInfra.schemeHomOverComp Q (RelativeGroupLaw.idPoint (f := f))) := by
  have e : ∀ z : SchemeHomOver t f,
      NeronModelInfra.schemeHomOverComp z (RelativeGroupLaw.idPoint (f := f)) = z :=
    fun z => Subtype.ext (Category.comp_id z.1)
  simp only [e]

/-- U2 step: `act` turns sums into products of points.
Source: FLT (2026) at 6e837e75, Def. `CerednikDrinfeld.QM.LatticeAction`, field `act_add` at the identity point
(checked against source). -/
theorem actPt_add (W : WeilAction O f L) (x y : O) :
    actPt W (x + y) = L.mul f (actPt W x) (actPt W y) := by
  have e : ∀ z : O, pushPt (W.act z) (W.act_over z) (RelativeGroupLaw.idPoint (f := f)) = actPt W z :=
    fun z => Subtype.ext (Category.id_comp (W.act z))
  have h := W.act_add x y f (RelativeGroupLaw.idPoint (f := f))
  rw [e, e, e] at h
  exact h

/-- U2 step: `act 1` is the identity point.
Source: FLT (2026) at 6e837e75, Def. `CerednikDrinfeld.QM.LatticeAction`, field `act_one` (checked against
source). -/
theorem actPt_one (W : WeilAction O f L) : actPt W 1 = RelativeGroupLaw.idPoint (f := f) :=
  Subtype.ext W.act_one

/-- U2 step: composing the points `act x` and `act y` gives `act (y * x)`.
Source: FLT (2026) at 6e837e75, Def. `CerednikDrinfeld.QM.LatticeAction`, field `act_mul` (checked against
source). -/
theorem actPt_mul (W : WeilAction O f L) (x y : O) :
    NeronModelInfra.schemeHomOverComp (actPt W x) (actPt W y) = actPt W (y * x) :=
  Subtype.ext (W.act_mul y x).symm

/-- U2 step: `act 0` is the unit point.
Source: FLT (2026) at 6e837e75, Def. `RelativeGroupLaw.pointGroup` (checked against source); cancellation in the
point group. -/
theorem actPt_zero (W : WeilAction O f L) : actPt W 0 = L.one f := by
  let _ := L.pointGroup f
  have h : actPt W 0 * actPt W 0 = actPt W 0 * 1 := by
    rw [mul_one]
    have e := actPt_add W 0 0
    rw [add_zero] at e
    exact e.symm
  exact mul_left_cancel h

/-- U2 step: `act` of a natural number `M` is the `M`-fold sum of the identity point.
Source: FLT (2026) at 6e837e75, Def. `RelativeGroupLaw.nsmul` (checked against source). -/
theorem nsmul_idPoint_eq_actPt (W : WeilAction O f L) (M : ℕ) :
    L.nsmul f M (RelativeGroupLaw.idPoint (f := f)) = actPt W (M : O) := by
  induction M with
  | zero => rw [RelativeGroupLaw.nsmul_zero, Nat.cast_zero, actPt_zero]
  | succ k ih => rw [RelativeGroupLaw.nsmul_succ, ih, Nat.cast_succ, actPt_add, actPt_one]

/-- U2 step: in the commutative point group, `idPoint ^ n * act y = act (n + y)` for every integer `n`.
Source: FLT (2026) at 6e837e75, Def. `RelativeGroupLaw.pointCommGroup` (checked against source); induction on `n`. -/
theorem zpow_mul_actPt (hc : L.IsCommutative) (W : WeilAction O f L) (n : ℤ) (y : O) :
    (letI := L.pointCommGroup hc f; (RelativeGroupLaw.idPoint (f := f)) ^ n * actPt W y) =
      actPt W ((n : O) + y) := by
  let _ := L.pointCommGroup hc f
  have hpow : ∀ m : ℤ, (RelativeGroupLaw.idPoint (f := f)) ^ m = actPt W (m : O) := by
    intro m
    refine Int.induction_on m ?_ ?_ ?_
    · rw [zpow_zero, Int.cast_zero]
      exact (actPt_zero W).symm
    · intro k ih
      rw [zpow_add_one, ih, ← actPt_one W, Int.cast_add, Int.cast_one]
      exact (actPt_add W _ _).symm
    · intro k ih
      rw [zpow_sub_one, ih]
      have e : actPt W (((-(k : ℤ)) : ℤ) : O) =
          actPt W ((((-(k : ℤ)) - 1 : ℤ)) : O) * RelativeGroupLaw.idPoint (f := f) := by
        rw [← actPt_one W]
        have h1 := actPt_add W ((((-(k : ℤ)) - 1 : ℤ)) : O) 1
        rw [show ((((-(k : ℤ)) - 1 : ℤ)) : O) + 1 = (((-(k : ℤ)) : ℤ) : O) by push_cast; ring] at h1
        exact h1
      rw [e, mul_inv_cancel_right]
  rw [hpow n]
  exact (actPt_add W _ _).symm

end Action

/-! ## Degrees -/

/-- U2 step: if `z * w = M` in `O` with `M ≠ 0` a natural number, then `deg(act z) ≤ M ^ (2 g)` on a
`g`-dimensional abelian variety over an algebraically closed field.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, Thm.
`RelativeGroupLaw.isFinite_endKerStr_and_endDegree_ne_zero_of_hom_of_schemeHomOverComp_eq_nsmul`, Thm.
`RelativeGroupLaw.endDegree_schemeHomOverComp_eq_mul_of_ne_zero` and Thm. `RelativeGroupLaw.endDegree_nsmul_idPoint_eq_pow`
(ported; statements checked against source). -/
theorem endDegree_actPt_le_of_mul_eq {O : Type} [CommRing O] (K : Type) [Field K] [IsAlgClosed K]
    {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K)) (L : RelativeGroupLaw K f) (hc : L.IsCommutative)
    (hA : AbelianSchemePropertyBundle K f) (g : ℕ) [SmoothOfRelativeDimension g f] (W : WeilAction O f L)
    (z w : O) (M : ℕ) (hM : M ≠ 0) (hzw : z * w = (M : O)) :
    L.endDegree (actPt W z) ≤ M ^ (2 * g) := by
  have hzw' : NeronModelInfra.schemeHomOverComp (actPt W z) (actPt W w) =
      L.nsmul f M (RelativeGroupLaw.idPoint (f := f)) := by
    rw [actPt_mul, mul_comm, hzw, nsmul_idPoint_eq_actPt W]
  have hwz' : NeronModelInfra.schemeHomOverComp (actPt W w) (actPt W z) =
      L.nsmul f M (RelativeGroupLaw.idPoint (f := f)) := by
    rw [actPt_mul, hzw, nsmul_idPoint_eq_actPt W]
  have hz0 := (RelativeGroupLaw.isFinite_endKerStr_and_endDegree_ne_zero_of_hom_of_schemeHomOverComp_eq_nsmul
    K f L hc hA g (actPt W z) (actPt W w) (actPt_hom W z) (actPt_hom W w) M hM hzw').2
  have hw0 := (RelativeGroupLaw.isFinite_endKerStr_and_endDegree_ne_zero_of_hom_of_schemeHomOverComp_eq_nsmul
    K f L hc hA g (actPt W w) (actPt W z) (actPt_hom W w) (actPt_hom W z) M hM hwz').2
  have hmul := RelativeGroupLaw.endDegree_schemeHomOverComp_eq_mul_of_ne_zero K f L hc hA g (actPt W z)
    (actPt W w) (actPt_hom W z) (actPt_hom W w) hz0 hw0
  rw [hzw', RelativeGroupLaw.endDegree_nsmul_idPoint_eq_pow K f L hc hA g M (Nat.pos_of_ne_zero hM)] at hmul
  calc L.endDegree (actPt W z) ≤ L.endDegree (actPt W z) * L.endDegree (actPt W w) :=
        Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hw0)
    _ = M ^ (2 * g) := hmul.symm

/-! ## The polynomial side -/

/-- U2 step: an element of a ring with a finite `ℤ`-basis is a root of a nonzero integer polynomial.
Source: Mathlib, `IsIntegral.of_finite` (a finite algebra is integral; checked against source). -/
theorem exists_polynomial_ne_zero_aeval_eq_zero {O : Type} [CommRing O] {r : ℕ} (β : Fin r → O)
    (hβ : ∀ x : O, ∃! c : Fin r → ℤ, x = ∑ j, c j • β j) (y : O) :
    ∃ p : Polynomial ℤ, p ≠ 0 ∧ Polynomial.aeval y p = 0 := by
  classical
  have hspan : Submodule.span ℤ (Set.range β) = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ?_
    obtain ⟨c, hc, -⟩ := hβ x
    rw [hc]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hfin : Module.Finite ℤ O :=
    ⟨⟨Finset.univ.image β, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hspan]⟩⟩
  obtain ⟨p, hpm, hpy⟩ := IsIntegral.of_finite ℤ y
  refine ⟨p, hpm.ne_zero, ?_⟩
  rw [Polynomial.aeval_def]
  exact hpy

/-- U2 step: for a root `y` of `p : ℤ[X]` and an integer `n`, some `w` has `(n + y) * w = p(-n)²`.
Source: Mathlib, `Polynomial.dvd_iff_isRoot` (the factor theorem; checked against source). -/
theorem exists_mul_eq_natCast {O : Type} [CommRing O] (p : Polynomial ℤ) (y : O)
    (hpy : Polynomial.aeval y p = 0) (n : ℤ) :
    ∃ w : O, ((n : O) + y) * w = (((p.eval (-n)).natAbs ^ 2 : ℕ) : O) := by
  have hroot : (p - Polynomial.C (p.eval (-n))).IsRoot (-n) := by
    simp [Polynomial.IsRoot]
  obtain ⟨h, hh⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  refine ⟨-((p.eval (-n) : ℤ) : O) * Polynomial.aeval y h, ?_⟩
  have e0 := congrArg (Polynomial.aeval y) hh
  simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, hpy, zero_sub] at e0
  simp only [eq_intCast, Int.cast_neg] at e0
  have hM : (((p.eval (-n)).natAbs ^ 2 : ℕ) : O) = ((p.eval (-n) : ℤ) : O) ^ 2 := by
    rw [← Int.cast_natCast, Nat.cast_pow, Int.natAbs_sq, Int.cast_pow]
  rw [hM]
  linear_combination ((p.eval (-n) : ℤ) : O) * e0

/-- U2 step: a nonzero integer polynomial misses `m` integer nodes `n` (`p(-n) ≠ 0`).
Source: Mathlib, `Polynomial.card_roots'` (at most `natDegree p` roots; checked against source). -/
theorem exists_nodes (p : Polynomial ℤ) (hp : p ≠ 0) (m : ℕ) :
    ∃ s : Finset ℤ, s.card = m ∧ ∀ n ∈ s, p.eval (-n) ≠ 0 := by
  classical
  let T : Finset ℤ := (Finset.range (m + p.natDegree)).image (fun i : ℕ => (i : ℤ))
  have hT : T.card = m + p.natDegree := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hbad : (T.filter (fun n => ¬ p.eval (-n) ≠ 0)).card ≤ p.natDegree := by
    calc (T.filter (fun n => ¬ p.eval (-n) ≠ 0)).card
        ≤ (p.roots.toFinset.image (fun a => -a)).card := by
          apply Finset.card_le_card
          intro n hn
          rw [Finset.mem_filter, not_not] at hn
          rw [Finset.mem_image]
          refine ⟨-n, ?_, neg_neg n⟩
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
          exact hn.2
      _ ≤ p.roots.toFinset.card := Finset.card_image_le
      _ ≤ Multiset.card p.roots := Multiset.toFinset_card_le _
      _ ≤ p.natDegree := Polynomial.card_roots' p
  have hsplit := Finset.card_filter_add_card_filter_not (s := T) (fun n => p.eval (-n) ≠ 0)
  have hge : m ≤ (T.filter (fun n => p.eval (-n) ≠ 0)).card := by omega
  obtain ⟨s, hss, hsc⟩ := Finset.exists_subset_card_eq hge
  exact ⟨s, hsc, fun n hn => (Finset.mem_filter.mp (hss hn)).2⟩

/-! ## The bound -/

/-- U2 / W2a.3a body: the degree of `act y` is bounded independently of the Weil action.
Source: FLT, anthropics/fermats-last-theorem (2026) at 6e837e75, Thm.
`CerednikDrinfeld.QM.isFinite_endKerStr_act_and_finrank_eq_natAbs_sq`
(`Theorems/Thm_CerednikDrinfeld_QM_isFinite_endKerStr_act_and_finrank_eq_natAbs_sq.lean`; statement checked against
source), adapted from the reduced-norm degree count of a quaternion order to a bound for a ring with a finite
`ℤ`-basis, through FLT's Thm.
`RelativeGroupLaw.exists_polynomial_eval_eq_endDegree_zpow_mul_of_abelianSchemePropertyBundle` (ported) and Mathlib's
`Lagrange.eq_interpolate`. -/
theorem weilAction_exists_endDegree_le_aux (O : Type) [CommRing O]
    {r : ℕ} (β : Fin r → O) (hβ : ∀ x : O, ∃! c : Fin r → ℤ, x = ∑ j, c j • β j) (g : ℕ) (y : O) :
    ∃ D : ℕ, ∀ (K : Type) [Field K] [IsAlgClosed K] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of K))
      (L : RelativeGroupLaw K f) (_ : L.IsCommutative) (_ : AbelianSchemePropertyBundle K f)
      [SmoothOfRelativeDimension g f] (W : WeilAction O f L),
      L.endDegree ⟨W.act y, W.act_over y⟩ ≤ D := by
  classical
  obtain ⟨p, hp0, hpy⟩ := exists_polynomial_ne_zero_aeval_eq_zero β hβ y
  obtain ⟨s, hs_card, hs⟩ := exists_nodes p hp0 (2 * g + 1)
  refine ⟨⌈∑ n ∈ s, ((((p.eval (-n)).natAbs ^ 2) ^ (2 * g) : ℕ) : ℚ) *
      |(Lagrange.basis s (Int.cast : ℤ → ℚ) n).eval 0|⌉₊, ?_⟩
  intro K _ _ A f L hc hA _ W
  obtain ⟨P, hPdeg, hP⟩ :=
    RelativeGroupLaw.exists_polynomial_eval_eq_endDegree_zpow_mul_of_abelianSchemePropertyBundle K f L hc hA g
      (RelativeGroupLaw.idPoint (f := f)) (actPt W y) idPoint_hom (actPt_hom W y)
  have hPn : ∀ n : ℤ, ((L.endDegree (actPt W ((n : O) + y)) : ℕ) : ℚ) = P.eval (n : ℚ) := by
    intro n
    rw [← zpow_mul_actPt hc W n y]
    exact hP n
  have hval : ∀ n ∈ s, 0 ≤ P.eval (n : ℚ) ∧
      P.eval (n : ℚ) ≤ ((((p.eval (-n)).natAbs ^ 2) ^ (2 * g) : ℕ) : ℚ) := by
    intro n hn
    obtain ⟨w, hw⟩ := exists_mul_eq_natCast p y hpy n
    have hle := endDegree_actPt_le_of_mul_eq K f L hc hA g W _ w _
      (pow_ne_zero 2 (Int.natAbs_ne_zero.mpr (hs n hn))) hw
    refine ⟨?_, ?_⟩
    · rw [← hPn n]
      exact Nat.cast_nonneg _
    · rw [← hPn n]
      exact_mod_cast hle
  have hdeg : P.degree < (s.card : WithBot ℕ) := by
    refine (Polynomial.degree_le_natDegree).trans_lt ?_
    rw [hs_card]
    exact_mod_cast Nat.lt_succ_of_le hPdeg
  have hinterp : P = Lagrange.interpolate s (Int.cast : ℤ → ℚ) (fun n => P.eval (n : ℚ)) :=
    Lagrange.eq_interpolate (Int.cast_injective.injOn) hdeg
  have h0 : ((L.endDegree (actPt W y) : ℕ) : ℚ) = P.eval 0 := by
    have e := hPn 0
    rw [Int.cast_zero, zero_add, Int.cast_zero] at e
    exact e
  have key : ((L.endDegree (actPt W y) : ℕ) : ℚ) ≤
      ∑ n ∈ s, ((((p.eval (-n)).natAbs ^ 2) ^ (2 * g) : ℕ) : ℚ) *
        |(Lagrange.basis s (Int.cast : ℤ → ℚ) n).eval 0| := by
    rw [h0, congrArg (Polynomial.eval 0) hinterp, Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    calc P.eval (n : ℚ) * (Lagrange.basis s (Int.cast : ℤ → ℚ) n).eval 0
        ≤ |P.eval (n : ℚ) * (Lagrange.basis s (Int.cast : ℤ → ℚ) n).eval 0| := le_abs_self _
      _ = |P.eval (n : ℚ)| * |(Lagrange.basis s (Int.cast : ℤ → ℚ) n).eval 0| := abs_mul _ _
      _ ≤ ((((p.eval (-n)).natAbs ^ 2) ^ (2 * g) : ℕ) : ℚ) *
          |(Lagrange.basis s (Int.cast : ℤ → ℚ) n).eval 0| := by
        rw [abs_of_nonneg (hval n hn).1]
        exact mul_le_mul_of_nonneg_right (hval n hn).2 (abs_nonneg _)
  show L.endDegree (actPt W y) ≤ _
  exact_mod_cast key.trans (Nat.le_ceil _)

end HodgeLean.Foundations.Library.Families.WeilModuliU2DegreeProofs

end
