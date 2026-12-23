module

public import HodgeLean.Foundations.Library.Hilbert.CechFiniteKoszul
public import HodgeLean.Foundations.Library.Hilbert.CechHomogeneousPartition
public import HodgeLean.Foundations.Library.Hilbert.CechPolynomialOperators

@[expose] public section

/-! # Homogeneous Koszul contractions for a redundant native coordinate -/
noncomputable section
open ProjSpaceCech MvPolynomial
open scoped BigOperators
namespace HodgeLean.Foundations.Library.Hilbert

/-- The incidence sign in the polynomial ring is the constant polynomial
of the original complex incidence sign. -/
theorem finiteCechSign_polynomial {n : ℕ} (S : Finset (Fin (n + 1))) (j : Fin (n + 1)) :
    finiteCechSign (R := MvPolynomial (Fin (n + 1)) ℂ) S j = C (finiteCechSign (R := ℂ) S j) := by
  simp only [finiteCechSign, map_pow, map_neg, map_one]

/-- The polynomial-module Koszul differential is the literal coordinate-power
numerator differential on the native carrier. -/
theorem finiteCechKoszulD_native {n : ℕ} (D : GradedModule ℂ n) (N : ℕ)
    (f : Finset (Fin (n + 1)) → D.M) (S : Finset (Fin (n + 1))) :
    letI := nativePolynomialModule D
    finiteCechKoszulD (fun j => (X j : MvPolynomial (Fin (n + 1)) ℂ) ^ N) f S =
      ∑ j ∈ S, finiteCechSign (R := ℂ) S j • (D.xMul j ^ N) (f (S.erase j)) := by
  letI := nativePolynomialModule D
  unfold finiteCechKoszulD
  apply Finset.sum_congr rfl
  intro j _
  change nativePolynomialOperator D
    (finiteCechSign (R := MvPolynomial (Fin (n + 1)) ℂ) S j * X j ^ N) (f (S.erase j)) = _
  rw [finiteCechSign_polynomial, map_mul, nativePolynomialOperator_C,
    map_pow, nativePolynomialOperator_X]
  rfl

/-- The insertion coefficients act on the original homogeneous numerators. -/
theorem finiteCechKoszulH_native {n : ℕ} (D : GradedModule ℂ n)
    (b : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ)
    (f : Finset (Fin (n + 1)) → D.M) (S : Finset (Fin (n + 1))) :
    letI := nativePolynomialModule D
    finiteCechKoszulH b f S = ∑ j ∈ Finset.univ \ S, finiteCechSign (R := ℂ) S j •
      nativePolynomialOperator D (b j) (f (insert j S)) := by
  letI := nativePolynomialModule D
  unfold finiteCechKoszulH
  apply Finset.sum_congr rfl
  intro j _
  change nativePolynomialOperator D
    (finiteCechSign (R := MvPolynomial (Fin (n + 1)) ℂ) S j * b j) (f (insert j S)) = _
  rw [finiteCechSign_polynomial, map_mul, nativePolynomialOperator_C]
  rfl

/-- Checked: a redundant first coordinate has a homogeneous Koszul partition
using only the remaining coordinates. Its first coefficient is exactly zero,
so the resulting insertion homotopy preserves relative support.
Source: Hartshorne II.2, Proposition 2.2, and III.4, homogeneous power partitions. -/
theorem nativeRedundantCoordinate_partition {n : ℕ} (D : GradedModule ℂ (n + 1))
    (w : Fin (n + 1) → ℂ) (hrel : D.xMul 0 = ∑ j, w j • D.xMul j.succ) (N : ℕ) :
    ∃ K : ℕ, N ≤ K ∧ ∃ b : Fin (n + 1 + 1) → MvPolynomial (Fin (n + 1 + 1)) ℂ,
      b 0 = 0 ∧ (∀ j, (b j).IsHomogeneous (K - N)) ∧
      nativePolynomialOperator D (∑ j, X j ^ N * b j) = D.xMul 0 ^ K := by
  classical
  obtain ⟨K, hK, b, hb, he⟩ := homogeneous_coordinate_power_partition w N
  let B : Fin (n + 1 + 1) → MvPolynomial (Fin (n + 1 + 1)) ℂ :=
    Fin.cases 0 (fun j => rename Fin.succ (b j))
  refine ⟨K, hK, B, rfl, ?_, ?_⟩
  · intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact isHomogeneous_zero _ _ _
    · exact (hb j).rename_isHomogeneous
  · have hB : (∑ j, X j ^ N * B j) =
        rename Fin.succ ((∑ j, w j • X j) ^ K) := by
      rw [Fin.sum_univ_succ]
      simp only [B, Fin.cases_zero, Fin.cases_succ, mul_zero, zero_add]
      rw [← he, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_mul, map_pow, rename_X, mul_comm]
    rw [hB, map_pow, map_pow]
    congr 1
    rw [map_sum, map_sum]
    simp only [map_sum, map_smul, rename_X, nativePolynomialOperator_X]
    exact hrel.symm

/-- A homogeneous insertion contraction has the required numerator degree. -/
theorem finiteCechKoszulH_native_grade {n : ℕ} (D : GradedModule ℂ n) (N r : ℕ)
    (b : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ)
    (hb : ∀ j, (b j).IsHomogeneous r)
    (f : Finset (Fin (n + 1)) → D.M)
    (hf : ∀ S, f S ∈ D.grade ((S.card : ℤ) * N)) (S : Finset (Fin (n + 1))) :
    letI := nativePolynomialModule D
    finiteCechKoszulH b f S ∈ D.grade (((S.card : ℤ) + 1) * N + (r : ℤ)) := by
  letI := nativePolynomialModule D
  rw [finiteCechKoszulH_native]
  apply Submodule.sum_mem
  intro j hj
  apply Submodule.smul_mem
  have h := nativePolynomialOperator_homogeneous_grade D (b j) (hb j) _ _ (hf (insert j S))
  rwa [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hj).2, Nat.cast_add, Nat.cast_one] at h

/-- The first zero insertion coefficient makes the contraction preserve
vanishing on all intersections which avoid coordinate zero. -/
theorem finiteCechKoszulH_native_supported {n : ℕ} (D : GradedModule ℂ n)
    (b : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ) (hb : b 0 = 0)
    (f : Finset (Fin (n + 1)) → D.M) (hf : ∀ S, 0 ∉ S → f S = 0)
    (S : Finset (Fin (n + 1))) (hS : 0 ∉ S) :
    letI := nativePolynomialModule D
    finiteCechKoszulH b f S = 0 := by
  letI := nativePolynomialModule D
  rw [finiteCechKoszulH_native]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j = 0
  · subst j
    rw [hb, map_zero, LinearMap.zero_apply, smul_zero]
  · rw [hf _ (by simpa only [Finset.mem_insert, not_or] using And.intro (Ne.symm hj) hS),
      map_zero, smul_zero]

#print axioms finiteCechSign_polynomial
#print axioms finiteCechKoszulD_native
#print axioms finiteCechKoszulH_native
#print axioms nativeRedundantCoordinate_partition
#print axioms finiteCechKoszulH_native_grade
#print axioms finiteCechKoszulH_native_supported
end HodgeLean.Foundations.Library.Hilbert
