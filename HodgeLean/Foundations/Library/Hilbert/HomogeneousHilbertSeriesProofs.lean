module

public import HodgeLean.Foundations.Library.Hilbert.HilbertData
public import HodgeLean.Ported.NYLL.SchemeTheory.ProjectiveSpace.Basic
public import Mathlib.RingTheory.Polynomial.HilbertPoly

import HodgeLean.Foundations.Library.Hilbert.HomogeneousHilbertPolynomialProofs
import HodgeLean.Foundations.Library.Hilbert.ProjectiveConeChart
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial

/-! # Proof targets for Hilbert series of homogeneous coordinate rings -/

@[expose] public section

noncomputable section

open AlgebraicGeometry MvPolynomial

namespace HodgeLean.Foundations.Library.Hilbert

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HomogeneousHilbertSeriesProofs

/-- The class of the constant polynomial one survives in degree zero
of every proper homogeneous quotient. -/
theorem quotientHilbertFunction_zero_pos_of_ne_top
    (n : ℕ) (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (hI : I ≠ ⊤) :
    0 < quotientHilbertFunction n I 0 := by
  unfold quotientHilbertFunction
  letI := degree_quotient_finite n I 0
  apply Module.finrank_pos_iff_exists_ne_zero.mpr
  have hone : (1 : MvPolynomial (Fin (n + 1)) ℂ) ∈
      homogeneousSubmodule (Fin (n + 1)) ℂ 0 := by
    rw [mem_homogeneousSubmodule]
    simpa only [map_one] using (isHomogeneous_C (σ := Fin (n + 1)) (1 : ℂ))
  refine ⟨Submodule.Quotient.mk ⟨1, hone⟩, fun h ↦ hI ?_⟩
  exact I.eq_top_iff_one.mpr ((Submodule.Quotient.mk_eq_zero (equationSpace n I 0)).mp h)

#print axioms quotientHilbertFunction_zero_pos_of_ne_top

/-- The degree of the eventual cumulative polynomial determines the
cancellation of a Hilbert series numerator. -/
theorem numerator_cancellation_of_cumulative_degree
    (n d : ℕ) (f : ℕ → ℕ) (hf : 0 < f 0) (N P : Polynomial ℚ)
    (hN : ∀ t : ℕ, (f t : ℚ) =
      ((N : PowerSeries ℚ) * PowerSeries.invOneSubPow ℚ (n + 1)).coeff t)
    (hP : ∃ cutoff : ℕ, ∀ t > cutoff,
      (∑ i ∈ Finset.range (t + 1), (f i : ℚ)) = P.eval (t : ℚ))
    (hd : P.natDegree = d) :
    d + N.rootMultiplicity 1 = n + 1 ∧
      ∃ Q : Polynomial ℚ, Q.eval 1 ≠ 0 ∧
        N = Q * (1 - Polynomial.X) ^ N.rootMultiplicity 1 := by
  have hcumulative (t : ℕ) :
      ((N : PowerSeries ℚ) * PowerSeries.invOneSubPow ℚ (n + 1 + 1)).coeff t =
        ∑ i ∈ Finset.range (t + 1), (f i : ℚ) := by
    rw [PowerSeries.invOneSubPow_add, Units.val_mul, ← mul_assoc, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hN, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]
    simp only [PowerSeries.coeff_mk, Nat.choose_zero_right, Nat.cast_one, mul_one]
  obtain ⟨cutoff, hcutoff⟩ := hP
  have hpoly : P = Polynomial.hilbertPoly N (n + 1 + 1) :=
    Polynomial.eq_hilbertPoly_of_forall_coeff_eq_eval cutoff fun t ht ↦
      (hcumulative t).trans (hcutoff t ht)
  have hPne : P ≠ 0 := by
    intro hzero
    have hpos : 0 < ∑ i ∈ Finset.range (cutoff + 1 + 1), (f i : ℚ) :=
      Finset.sum_pos' (fun i _ ↦ Nat.cast_nonneg (f i))
        ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _), Nat.cast_pos.mpr hf⟩
    rw [hcutoff (cutoff + 1) (Nat.lt_succ_self cutoff), hzero, Polynomial.eval_zero] at hpos
    exact (lt_irrefl 0) hpos
  have hpolyne : Polynomial.hilbertPoly N (n + 1 + 1) ≠ 0 := hpoly ▸ hPne
  have hNne : N ≠ 0 := by
    intro hzero
    apply hpolyne
    rw [hzero, Polynomial.hilbertPoly_zero_left]
  have hlt : N.rootMultiplicity 1 < n + 1 + 1 := by
    by_contra! hle
    exact hpolyne (Polynomial.hilbertPoly_eq_zero_of_le_rootMultiplicity_one hle)
  have hdegree := Polynomial.natDegree_hilbertPoly_of_ne_zero_of_rootMultiplicity_lt hNne hlt
  rw [← hpoly, hd] at hdegree
  refine ⟨by omega, ?_⟩
  obtain ⟨q, hq, hndvd⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd N hNne 1
  have hqeval : q.eval 1 ≠ 0 := fun heval ↦ hndvd (Polynomial.dvd_iff_isRoot.mpr heval)
  refine ⟨q * (-1) ^ N.rootMultiplicity 1, ?_, ?_⟩
  · rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one]
    exact mul_ne_zero hqeval (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  · simp only [mul_assoc, ← mul_pow, neg_mul, one_mul, neg_sub]
    exact hq.trans (mul_comm _ _)

#print axioms numerator_cancellation_of_cumulative_degree

private theorem quotient_dimension_le (n d : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hd : ringKrullDim (MvPolynomial (Fin (n + 1)) ℂ ⧸ I) = (d : ℕ)) :
    d ≤ n + 1 := by
  have hdim : ringKrullDim (MvPolynomial (Fin (n + 1)) ℂ) = ((n + 1 : ℕ) : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    simp
  have hle := ringKrullDim_le_of_surjective (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective
  rw [hd, hdim] at hle
  exact ENat.natCast_le_natCast.mp (WithBot.coe_le_coe.mp hle)

private theorem raise_numerator_denominator (Q : Polynomial ℚ) {d m k : ℕ}
    (hsum : d + m = k) :
    ((Q * (1 - Polynomial.X) ^ m : Polynomial ℚ) : PowerSeries ℚ) *
        PowerSeries.invOneSubPow ℚ k =
      (Q : PowerSeries ℚ) * PowerSeries.invOneSubPow ℚ d := by
  subst k
  rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one,
    Polynomial.coe_X, mul_assoc,
    PowerSeries.one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val]

end HomogeneousHilbertSeriesProofs

theorem quotientHilbertFunction_exists_numerator_aux
    (n : ℕ) (I : HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) ℂ)) :
    ∃ N : Polynomial ℚ, ∀ t : ℕ,
      (quotientHilbertFunction n I.toIdeal t : ℚ) =
        ((N : PowerSeries ℚ) * PowerSeries.invOneSubPow ℚ (n + 1)).coeff t := by
  by_cases hI : I.toIdeal = ⊤
  · refine ⟨0, fun t ↦ ?_⟩
    have he : equationSpace n I.toIdeal t = ⊤ := by
      rw [hI]
      apply top_unique
      intro a _
      change a.val ∈ (⊤ : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
      exact Submodule.mem_top
    have hz : quotientHilbertFunction n I.toIdeal t = 0 := by
      unfold quotientHilbertFunction
      rw [he]
      exact Module.finrank_zero_of_subsingleton
    simp only [hz, Nat.cast_zero, Polynomial.coe_zero, zero_mul, map_zero]
  · obtain ⟨d, hd⟩ :=
      HomogeneousHilbertPolynomialProofs.quotient_dimension_exists_nat I.toIdeal hI
    obtain ⟨Q, _, hQ⟩ := HomogeneousHilbertPolynomialProofs.exists_normalized_numerator I d hd
    have hsum := Nat.add_sub_of_le (HomogeneousHilbertSeriesProofs.quotient_dimension_le n d _ hd)
    refine ⟨Q * (1 - Polynomial.X) ^ (n + 1 - d), fun t ↦ ?_⟩
    rw [HomogeneousHilbertSeriesProofs.raise_numerator_denominator Q hsum]
    exact hQ t

theorem quotientHilbertFunction_numerator_cancellation_aux
    (n : ℕ) (I : HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) ℂ))
    (hprime : I.toIdeal.IsPrime) (d : ℕ)
    (hd : ringKrullDim (MvPolynomial (Fin (n + 1)) ℂ ⧸ I.toIdeal) = (d : ℕ))
    (N : Polynomial ℚ)
    (hN : ∀ t : ℕ, (quotientHilbertFunction n I.toIdeal t : ℚ) =
      ((N : PowerSeries ℚ) * PowerSeries.invOneSubPow ℚ (n + 1)).coeff t) :
    d + N.rootMultiplicity 1 = n + 1 ∧
      ∃ Q : Polynomial ℚ, Q.eval 1 ≠ 0 ∧
        N = Q * (1 - Polynomial.X) ^ N.rootMultiplicity 1 := by
  have _hproper : I.toIdeal ≠ ⊤ := hprime.ne_top
  obtain ⟨Q, hQ, hcoeff⟩ :=
    HomogeneousHilbertPolynomialProofs.exists_normalized_numerator I d hd
  have hdn := HomogeneousHilbertSeriesProofs.quotient_dimension_le n d I.toIdeal hd
  let m := n + 1 - d
  have hsum : d + m = n + 1 := Nat.add_sub_of_le hdn
  have hraise :
      ((Q * (1 - Polynomial.X) ^ m : Polynomial ℚ) : PowerSeries ℚ) *
          PowerSeries.invOneSubPow ℚ (n + 1) =
        (Q : PowerSeries ℚ) * PowerSeries.invOneSubPow ℚ d :=
    HomogeneousHilbertSeriesProofs.raise_numerator_denominator Q hsum
  have he :
      (N : PowerSeries ℚ) * PowerSeries.invOneSubPow ℚ (n + 1) =
        ((Q * (1 - Polynomial.X) ^ m : Polynomial ℚ) : PowerSeries ℚ) *
          PowerSeries.invOneSubPow ℚ (n + 1) := by
    rw [hraise]
    apply PowerSeries.ext
    intro t
    exact (hN t).symm.trans (hcoeff t)
  have hfactor : N = Q * (1 - Polynomial.X) ^ m := by
    have hu := (PowerSeries.invOneSubPow ℚ (n + 1)).isUnit
    have he' := hu.mul_right_cancel he
    apply Polynomial.ext
    intro t
    simpa only [Polynomial.coeff_coe] using congrArg (PowerSeries.coeff t) he'
  have hsign : (1 - Polynomial.X : Polynomial ℚ) =
      Polynomial.C (-1) * (Polynomial.X - Polynomial.C 1) := by
    rw [map_neg, map_one, neg_one_mul, neg_sub]
  have hres : (Q * Polynomial.C (-1) ^ m).eval 1 ≠ 0 := by
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C]
    exact mul_ne_zero hQ (pow_ne_zero m (neg_ne_zero.mpr one_ne_zero))
  have hroot : N.rootMultiplicity 1 = m := by
    rw [hfactor, hsign, mul_pow, ← mul_assoc,
      Polynomial.rootMultiplicity_mul_X_sub_C_pow (fun h ↦ hres (by rw [h, Polynomial.eval_zero])),
      Polynomial.rootMultiplicity_eq_zero hres, zero_add]
  exact ⟨hroot.symm ▸ hsum, Q, hQ, hroot.symm ▸ hfactor⟩

theorem projectivePoint_ringKrullDim_quotient_eq_aux
    {K : Type*} [Field K] {n : ℕ}
    (y : Proj (homogeneousSubmodule (Fin (n + 1)) K)) :
    ringKrullDim (MvPolynomial (Fin (n + 1)) K ⧸ y.asHomogeneousIdeal.toIdeal) =
      topologicalKrullDim (closure ({y} : Set (Proj (homogeneousSubmodule (Fin (n + 1)) K)))) + 1 := by
  obtain ⟨i, hi⟩ : ∃ i : Fin (n + 1), X i ∉ y.asHomogeneousIdeal.toIdeal := by
    by_contra! h
    apply y.not_irrelevant_le
    exact (ProjSpace.irrelevant_le_span_X K n).trans (Ideal.span_le.mpr (Set.range_subset_iff.mpr h))
  let P := y.asHomogeneousIdeal.toIdeal
  letI : P.IsPrime := y.isPrime
  letI : IsDomain (MvPolynomial (Fin (n + 1)) K ⧸ P) := Ideal.Quotient.isDomain P
  letI : Algebra.FiniteType K (MvPolynomial (Fin (n + 1)) K ⧸ P) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K P) (Ideal.Quotient.mkₐ_surjective K P)
  have hx : Ideal.Quotient.mk P (X i) ≠ 0 :=
    fun h ↦ hi (Ideal.Quotient.eq_zero_iff_mem.mp h)
  rw [← ringKrullDim_away_eq_of_finiteType_domain K _ _ hx,
    projectiveCone_away_ringKrullDim_eq y i hi,
    projectiveClosure_basicOpen_krullDim_eq y i hi]

#print axioms quotientHilbertFunction_exists_numerator_aux
#print axioms quotientHilbertFunction_numerator_cancellation_aux
#print axioms projectivePoint_ringKrullDim_quotient_eq_aux

end HodgeLean.Foundations.Library.Hilbert
