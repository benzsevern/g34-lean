module

public import HodgeLean.Foundations.Library.Hilbert.CechRedundantExact
public import HodgeLean.Foundations.Library.Hilbert.CechPivotCochains

@[expose] public section

/-! # Relative Koszul contraction at an arbitrary coordinate -/
noncomputable section
open ProjSpaceCech MvPolynomial
open AlgebraicCurves.Cohomology.Cech.Proofs.ProjSpaceCech_Twist_finite_cohomology.ProjSpaceCech
namespace HodgeLean.Foundations.Library.Hilbert.PivotDeletion
variable {n : ℕ} (k : Fin (n + 1 + 1))

/-- Checked: a redundant pivot has a homogeneous power partition supported
away from that pivot.
Source: Hartshorne II.2, Proposition 2.2, and III.4. -/
theorem partition (D : GradedModule ℂ (n + 1)) (w : Fin (n + 1) → ℂ)
    (hrel : D.xMul k = ∑ j, w j • D.xMul (k.succAbove j)) (N : ℕ) :
    ∃ K : ℕ, N ≤ K ∧ ∃ b : Fin (n + 1 + 1) → MvPolynomial (Fin (n + 1 + 1)) ℂ,
      b k = 0 ∧ (∀ j, (b j).IsHomogeneous (K - N)) ∧
      nativePolynomialOperator D (∑ j, X j ^ N * b j) = D.xMul k ^ K := by
  classical
  obtain ⟨K, hK, b, hb, he⟩ := homogeneous_coordinate_power_partition w N
  let B : Fin (n + 1 + 1) → MvPolynomial (Fin (n + 1 + 1)) ℂ :=
    Fin.insertNth (α := fun _ => MvPolynomial (Fin (n + 1 + 1)) ℂ) k 0 (fun j => rename k.succAbove (b j))
  refine ⟨K, hK, B, Fin.insertNth_apply_same _ _ _, ?_, ?_⟩
  · intro j
    refine Fin.succAboveCases k ?_ (fun j => ?_) j
    · simp only [B, Fin.insertNth_apply_same]
      exact isHomogeneous_zero _ _ _
    · simp only [B, Fin.insertNth_apply_succAbove]
      exact (hb j).rename_isHomogeneous
  · have hB : (∑ j, X j ^ N * B j) =
        rename k.succAbove ((∑ j, w j • X j) ^ K) := by
      rw [Fin.sum_univ_succAbove _ k]
      simp only [B, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, mul_zero, zero_add]
      rw [← he, map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_mul, map_pow, rename_X, mul_comm]
    rw [hB, map_pow, map_pow]
    congr 1
    rw [map_sum, map_sum]
    simp only [map_sum, map_smul, rename_X, nativePolynomialOperator_X]
    exact hrel.symm

/-- Vanishing of the pivot coefficient preserves relative support. -/
theorem contraction_supported (D : GradedModule ℂ (n + 1))
    (b : Fin (n + 1 + 1) → MvPolynomial (Fin (n + 1 + 1)) ℂ) (hb : b k = 0)
    (f : Finset (Fin (n + 1 + 1)) → D.M) (hf : ∀ S, k ∉ S → f S = 0)
    (S : Finset (Fin (n + 1 + 1))) (hS : k ∉ S) :
    letI := nativePolynomialModule D
    finiteCechKoszulH b f S = 0 := by
  letI := nativePolynomialModule D
  rw [finiteCechKoszulH_native]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j = k
  · subst j
    rw [hb, map_zero, LinearMap.zero_apply, smul_zero]
  · rw [hf _ (by simpa only [Finset.mem_insert, not_or] using And.intro (Ne.symm hj) hS),
      map_zero, smul_zero]

#print axioms partition
#print axioms contraction_supported
end HodgeLean.Foundations.Library.Hilbert.PivotDeletion
