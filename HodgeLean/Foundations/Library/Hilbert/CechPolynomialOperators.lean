module

public import HodgeLean.Foundations.Library.Hilbert.CechCoordinateAlgebra

@[expose] public section

/-! # Homogeneous polynomials acting on native graded modules -/
noncomputable section
open ProjSpaceCech MvPolynomial
open scoped IsMulCommutative
namespace HodgeLean.Foundations.Library.Hilbert

/-- The polynomial action determined by the original commuting coordinate operators. -/
def nativePolynomialOperator {n : ℕ} (D : GradedModule ℂ n) :
    MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] Module.End ℂ D.M :=
  (nativeCoordinateAlgebra D).val.comp (aeval (nativeCoordinateGenerator D))

@[simp] theorem nativePolynomialOperator_X {n : ℕ} (D : GradedModule ℂ n)
    (j : Fin (n + 1)) : nativePolynomialOperator D (X j) = D.xMul j := by
  simp only [nativePolynomialOperator, AlgHom.comp_apply, aeval_X]
  rfl

@[simp] theorem nativePolynomialOperator_C {n : ℕ} (D : GradedModule ℂ n) (c : ℂ) :
    nativePolynomialOperator D (C c) = c • LinearMap.id := by
  exact (nativePolynomialOperator D).commutes c

/-- A monomial operator raises every actual native grade by its total degree. -/
theorem nativePolynomialOperator_monomial_grade {n : ℕ} (D : GradedModule ℂ n)
    (a : Fin (n + 1) →₀ ℕ) (c : ℂ) (t : ℤ) (x : D.M) (hx : x ∈ D.grade t) :
    nativePolynomialOperator D (monomial a c) x ∈ D.grade (t + (a.degree : ℤ)) := by
  classical
  induction a using Finsupp.induction with
  | zero =>
    change nativePolynomialOperator D (C c) x ∈ _
    rw [nativePolynomialOperator_C]
    simpa only [map_zero, Nat.cast_zero, add_zero, LinearMap.smul_apply,
      LinearMap.id_apply] using Submodule.smul_mem (D.grade t) c hx
  | @single_add j k a hj hk ih =>
    rw [monomial_single_add, map_mul, map_pow, nativePolynomialOperator_X]
    change (D.xMul j ^ k) (nativePolynomialOperator D (monomial a c) x) ∈ _
    have h := GradedModule.xMul_pow_mem_grade D j k _ _ ih
    convert h using 1
    simp only [map_add, Finsupp.degree_single, Nat.cast_add]
    congr 1
    omega

/-- Checked: a homogeneous polynomial in the actual coordinates raises
native grades by precisely its degree, without requiring a grading decomposition
or torsion-freeness of the carrier.
Source: Hartshorne II.5, polynomial multiplication on homogeneous localizations. -/
theorem nativePolynomialOperator_homogeneous_grade {n r : ℕ} (D : GradedModule ℂ n)
    (p : MvPolynomial (Fin (n + 1)) ℂ) (hp : p.IsHomogeneous r)
    (t : ℤ) (x : D.M) (hx : x ∈ D.grade t) :
    nativePolynomialOperator D p x ∈ D.grade (t + (r : ℤ)) := by
  classical
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
  | add p q _ _ ihp ihq =>
    rw [map_add, LinearMap.add_apply]
    exact Submodule.add_mem _ ihp ihq
  | monomial a c ha =>
    have he : a.degree = r := by
      rw [Finsupp.degree_eq_weight_one]
      exact ha
    simpa only [he] using nativePolynomialOperator_monomial_grade D a c t x hx

/-- The polynomial module action induced by the original coordinates. -/
def nativePolynomialModule {n : ℕ} (D : GradedModule ℂ n) :
    Module (MvPolynomial (Fin (n + 1)) ℂ) D.M :=
  Module.compHom D.M (nativePolynomialOperator D).toRingHom

#print axioms nativePolynomialOperator
#print axioms nativePolynomialOperator_X
#print axioms nativePolynomialOperator_C
#print axioms nativePolynomialOperator_monomial_grade
#print axioms nativePolynomialOperator_homogeneous_grade
#print axioms nativePolynomialModule
end HodgeLean.Foundations.Library.Hilbert
