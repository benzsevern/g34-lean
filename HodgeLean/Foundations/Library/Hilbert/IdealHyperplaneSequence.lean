module

public import HodgeLean.Foundations.Library.Hilbert.RegularitySteps
public import HodgeLean.Foundations.Library.Hilbert.IdealCech

@[expose] public section

/-! # Homogeneous preimages for a regular ideal hyperplane sequence -/
noncomputable section
open MvPolynomial ProjSpaceCech
attribute [local instance] MvPolynomial.gradedAlgebra
namespace HodgeLean.Foundations.Library.Hilbert

/-- Multiplication by the native equation is literal polynomial multiplication. -/
theorem ideal_linearEquation_apply (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (v : Fin (n + 1) → ℂ) (a : MvPolynomial (Fin (n + 1)) ℂ) :
    linearEquationOperator (idealCechModule n I) v a = a * (∑ j, v j • X j) := by
  change ((∑ j, v j • GradedModule.freeXMul ℂ n j) :
    MvPolynomial (Fin (n + 1)) ℂ →ₗ[ℂ] MvPolynomial (Fin (n + 1)) ℂ) a = _
  rw [LinearMap.sum_apply]
  simp only [LinearMap.smul_apply]
  change (∑ j, v j • (X j * a) : MvPolynomial (Fin (n + 1)) ℂ) =
    a * (∑ j, v j • (X j : MvPolynomial (Fin (n + 1)) ℂ))
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_smul_comm, mul_comm a]


/-- A nonzero coefficient vector gives a nonzero polynomial equation. -/
theorem linear_polynomial_ne_zero {n : ℕ} (v : Fin (n + 1) → ℂ) (hv : v ≠ 0) :
    (∑ j, v j • (X j : MvPolynomial (Fin (n + 1)) ℂ)) ≠ 0 := by
  classical
  intro hz
  apply hv
  funext j
  have h := congrArg (fun p : MvPolynomial (Fin (n + 1)) ℂ => p.coeff (Finsupp.single j 1)) hz
  simpa [coeff_sum, coeff_smul, coeff_X, Finsupp.single_eq_single_iff] using h

/-- Cancellation by a nonzero homogeneous linear equation lowers the degree by one. -/
theorem homogeneous_of_mul_linear {σ : Type*} (a l : MvPolynomial σ ℂ)
    (hl : l.IsHomogeneous 1) (hl0 : l ≠ 0) (d : ℕ)
    (ha : (a * l).IsHomogeneous (d + 1)) : a.IsHomogeneous d := by
  have he := DirectSum.coe_decompose_mul_of_right_mem_of_le
    (homogeneousSubmodule σ ℂ) (a := a) hl (Nat.le_add_left 1 d)
  rw [DirectSum.decompose_of_mem_same (homogeneousSubmodule σ ℂ) ha] at he
  simp only [Nat.add_sub_cancel] at he
  have ha' := mul_right_cancel₀ hl0 he
  rw [ha']
  exact (DirectSum.decompose (homogeneousSubmodule σ ℂ) a d).2


/-- A product with a linear equation cannot have degree zero unless it is zero. -/
theorem eq_zero_of_mul_linear_degree_zero {σ : Type*} (a l : MvPolynomial σ ℂ)
    (hl : l.IsHomogeneous 1) (hl0 : l ≠ 0) (ha : (a * l).IsHomogeneous 0) : a = 0 := by
  have he := DirectSum.coe_decompose_mul_of_right_mem_of_not_le
    (homogeneousSubmodule σ ℂ) (a := a) hl (by omega : ¬ (1 : ℕ) ≤ 0)
  rw [DirectSum.decompose_of_mem_same (homogeneousSubmodule σ ℂ) ha] at he
  exact (mul_eq_zero.mp he).resolve_right hl0


/-- Checked: regularity on S/I supplies the homogeneous preimages required by
native hyperplane exactness, including negative twists.
Source: Nitsure §2, proof of Theorem 2.3, the ideal hyperplane sequence. -/
theorem ideal_linearEquation_strict (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (v : Fin (n + 1) → ℂ) (hv : v ≠ 0)
    (hregular : ∀ a : MvPolynomial (Fin (n + 1)) ℂ,
      a * (∑ j, v j • X j) ∈ I → a ∈ I) :
    ∀ t a, linearEquationOperator (idealCechModule n I) v a ∈
      (idealCechModule n I).grade (t + 1) → a ∈ (idealCechModule n I).grade t := by
  change ∀ (t : ℤ) (a : MvPolynomial (Fin (n + 1)) ℂ),
    linearEquationOperator (idealCechModule n I) v a ∈
      (idealCechModule n I).grade (t + 1) → a ∈ (idealCechModule n I).grade t
  intro t a ha
  have haPoly : a * (∑ j, v j • X j) ∈ GradedModule.freeGrade ℂ n (t + 1) ⊓
      I.restrictScalars ℂ := by
    exact (ideal_linearEquation_apply n I v a) ▸ ha
  change a ∈ GradedModule.freeGrade ℂ n t ⊓ I.restrictScalars ℂ
  refine ⟨?_, hregular a haPoly.2⟩
  have hl : (∑ j, v j • (X j : MvPolynomial (Fin (n + 1)) ℂ)).IsHomogeneous 1 := by
    change (∑ j, v j • X j) ∈ homogeneousSubmodule (Fin (n + 1)) ℂ 1
    apply Submodule.sum_mem
    intro j _
    exact Submodule.smul_mem _ _ (isHomogeneous_X ℂ j)
  have hl0 := linear_polynomial_ne_zero v hv
  by_cases ht : 0 ≤ t
  · rw [GradedModule.freeGrade_of_nonneg ℂ n ht]
    have hp := haPoly.1
    rw [GradedModule.freeGrade_of_nonneg ℂ n (by omega : 0 ≤ t + 1)] at hp
    have he : (t + 1).toNat = t.toNat + 1 := by omega
    rw [he] at hp
    exact homogeneous_of_mul_linear a _ hl hl0 t.toNat hp
  · have hz : a = 0 := by
      by_cases ht1 : 0 ≤ t + 1
      · have hp := haPoly.1
        rw [GradedModule.freeGrade_of_nonneg ℂ n ht1] at hp
        have he : (t + 1).toNat = 0 := by omega
        rw [he] at hp
        exact eq_zero_of_mul_linear_degree_zero a _ hl hl0 hp
      · have hp := haPoly.1
        simp only [GradedModule.freeGrade, ht1, ite_false, Submodule.mem_bot] at hp
        exact (mul_eq_zero.mp hp).resolve_right hl0
    rw [hz]
    exact Submodule.zero_mem _

/-- A nonzero hyperplane equation is injective on the native ideal carrier. -/
theorem ideal_linearEquation_injective (n : ℕ)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (v : Fin (n + 1) → ℂ) (hv : v ≠ 0) :
    Function.Injective (linearEquationOperator (idealCechModule n I) v) := by
  change Function.Injective (fun a : MvPolynomial (Fin (n + 1)) ℂ =>
    (linearEquationOperator (idealCechModule n I) v a : MvPolynomial (Fin (n + 1)) ℂ))
  intro a b hab
  apply mul_right_cancel₀ (linear_polynomial_ne_zero v hv)
  exact (ideal_linearEquation_apply n I v a).symm.trans
    (hab.trans (ideal_linearEquation_apply n I v b))

#print axioms ideal_linearEquation_strict
#print axioms ideal_linearEquation_injective

#print axioms ideal_linearEquation_apply
#print axioms linear_polynomial_ne_zero
#print axioms homogeneous_of_mul_linear
#print axioms eq_zero_of_mul_linear_degree_zero
end HodgeLean.Foundations.Library.Hilbert
