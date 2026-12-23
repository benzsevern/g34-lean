module

public import Mathlib.Analysis.Normed.Algebra.Basic

@[expose] public section

/-! # Norm bounds for finite exponential polynomials -/
noncomputable section
namespace HodgeLean.Foundations.Program

/-- A finite exponential polynomial differs from the identity by at most
a dimension-dependent constant times its argument on the unit ball.
The estimate also applies to the zero algebra.
Source: Bourbaki, Lie Groups and Lie Algebras, ch. II, §6, no. 1,
finite exponentials; Schmid, Invent. Math. 22 (1973), §8. -/
theorem boundary_finite_exp_sub_one_bound
    {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (d : ℕ) (X : A) (hX : ‖X‖ ≤ 1) :
    ‖(∑ j ∈ Finset.range (d + 1), ((j.factorial : ℂ)⁻¹) • X ^ j) - 1‖ ≤
      (∑ j ∈ Finset.range d, ‖(((j + 1).factorial : ℂ)⁻¹)‖) * ‖X‖ := by
  have heq : (∑ j ∈ Finset.range (d + 1), ((j.factorial : ℂ)⁻¹) • X ^ j) - 1 =
      ∑ j ∈ Finset.range d, (((j + 1).factorial : ℂ)⁻¹) • X ^ (j + 1) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul,
      add_sub_cancel_right]
  rw [heq, Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [norm_smul]
  have hp : ‖X‖ ^ (j + 1) ≤ ‖X‖ := by
    rw [pow_succ]
    calc
      _ ≤ 1 * ‖X‖ := mul_le_mul_of_nonneg_right
        (pow_le_one₀ (norm_nonneg X) hX) (norm_nonneg X)
      _ = _ := one_mul _
  exact mul_le_mul_of_nonneg_left
    ((norm_pow_le' X (Nat.succ_pos j)).trans hp) (norm_nonneg _)

#print axioms boundary_finite_exp_sub_one_bound

/-- A finite polynomial in a normed algebra has a uniform polynomial norm
bound, without a nontriviality hypothesis on the algebra.
Source: Bourbaki, Topological Vector Spaces, ch. I, §2, continuous
multilinear operations; Schmid, Invent. Math. 22 (1973), §8. -/
theorem boundary_finite_polynomial_norm_bound
    {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (d : ℕ) (c : ℕ → ℂ) (X : A) :
    ‖∑ j ∈ Finset.range d, c j • X ^ j‖ ≤
      ((∑ j ∈ Finset.range d, ‖c j‖) * max ‖(1 : A)‖ 1) * (1 + ‖X‖) ^ d := by
  have hb : 1 ≤ 1 + ‖X‖ := by linarith [norm_nonneg X]
  have hm : 0 ≤ max ‖(1 : A)‖ 1 := (norm_nonneg _).trans (le_max_left _ _)
  have hpow : ∀ j ∈ Finset.range d,
      ‖X ^ j‖ ≤ max ‖(1 : A)‖ 1 * (1 + ‖X‖) ^ d := by
    intro j hj
    have hp : (1 + ‖X‖) ^ j ≤ (1 + ‖X‖) ^ d :=
      pow_le_pow_right₀ hb (Finset.mem_range.mp hj).le
    by_cases hj0 : j = 0
    · subst j
      rw [pow_zero]
      calc
        _ ≤ max ‖(1 : A)‖ 1 := le_max_left _ _
        _ ≤ max ‖(1 : A)‖ 1 * (1 + ‖X‖) ^ d :=
          le_mul_of_one_le_right hm (one_le_pow₀ hb)
    · calc
        _ ≤ ‖X‖ ^ j := norm_pow_le' X (Nat.pos_of_ne_zero hj0)
        _ ≤ (1 + ‖X‖) ^ j := pow_le_pow_left₀ (norm_nonneg _) (by linarith) j
        _ ≤ (1 + ‖X‖) ^ d := hp
        _ ≤ max ‖(1 : A)‖ 1 * (1 + ‖X‖) ^ d :=
          le_mul_of_one_le_left (by positivity) (le_max_right _ _)
  calc
    _ ≤ ∑ j ∈ Finset.range d, ‖c j • X ^ j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range d, ‖c j‖ *
        (max ‖(1 : A)‖ 1 * (1 + ‖X‖) ^ d) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hpow j hj) (norm_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; ring

#print axioms boundary_finite_polynomial_norm_bound
end HodgeLean.Foundations.Program
