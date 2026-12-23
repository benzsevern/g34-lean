module

public import HodgeLean.Foundations.Program.G34Native.PrintedCoxeterScalar
public import HodgeLean.Foundations.Program.G34Native.PrintedReflectionFinite
public import HodgeLean.Foundations.Program.G34Native.GaloisCurveCover

@[expose] public section

/-! # The quadratic group-ring generator from the printed matrices

The period-level square equation requires restriction to the primitive projector image.
-/
set_option maxHeartbeats 400000
noncomputable section
open HodgeLean.Papers
namespace HodgeLean.Foundations.Program.G34Native

/-- The scalar ω as a specified word in the printed group.
Source: the integer word certificate `printedIntegralCoxeter_fifth`. -/
def printedQuadraticScalar : PrintedReflectionGroup := (printedCoxeter ^ 5) ^ 4

/-- The specified word acts by the actual scalar ω in the reflection representation.
Source: `printedCoxeter_fifth` and ω² + ω + 1 = 0. -/
theorem printedQuadraticScalar_matrix :
    printedMatrix printedQuadraticScalar = skelg34_omega • (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
  rw [printedQuadraticScalar, map_pow, printedCoxeter_fifth, smul_pow, one_pow]
  congr 1
  linear_combination (skelg34_omega ^ 2 - skelg34_omega) * g34h_omega_sq_add

/-- The retained scalar word has cube one in the actual group.
Source: faithfulness and ω³ = 1. -/
theorem printedQuadraticScalar_cube : printedQuadraticScalar ^ 3 = 1 := by
  apply printedMatrix_injective
  rw [map_pow, map_one, printedQuadraticScalar_matrix, smul_pow, one_pow]
  have hω : skelg34_omega ^ 3 = 1 := by
    linear_combination (skelg34_omega - 1) * g34h_omega_sq_add
  rw [hω, one_smul]

/-- The retained scalar word is central in the actual group.
Source: `printedQuadraticScalar_matrix` and faithfulness. -/
theorem printedQuadraticScalar_central (g : PrintedReflectionGroup) :
    printedQuadraticScalar * g = g * printedQuadraticScalar := by
  apply printedMatrix_injective
  rw [map_mul, map_mul, printedQuadraticScalar_matrix,
    Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]

/-- The inverse scalar has the matrix ω² I.
Source: `printedQuadraticScalar_cube`. -/
theorem printedQuadraticScalar_inv_matrix :
    printedMatrix printedQuadraticScalar⁻¹ =
      skelg34_omega ^ 2 • (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
  have hi : printedQuadraticScalar⁻¹ = printedQuadraticScalar ^ 2 :=
    inv_eq_of_mul_eq_one_left (by rw [← pow_succ, printedQuadraticScalar_cube])
  rw [hi, map_pow, printedQuadraticScalar_matrix, smul_pow, one_pow]

/-- The integral group-ring element z - z⁻¹, for the retained scalar word z.
Source: G34 v1.5, Lemma 3.3; the quadratic action is ω - ω̄. -/
def printedQuadraticCoefficient (g : PrintedReflectionGroup) : ℤ := by
  classical
  exact (if g = printedQuadraticScalar then 1 else 0) -
    (if g = printedQuadraticScalar⁻¹ then 1 else 0)

/-- Inversion negates the integral coefficients, before passing to any representation.
Source: the group-ring involution g ↦ g⁻¹; Birkenhake–Lange, §§5.1, 12.1. -/
theorem printedQuadraticCoefficient_inverse (g : PrintedReflectionGroup) :
    printedQuadraticCoefficient g⁻¹ = -printedQuadraticCoefficient g := by
  classical
  simp only [printedQuadraticCoefficient, inv_eq_iff_eq_inv, inv_inv]
  by_cases h : g = printedQuadraticScalar <;>
    by_cases h' : g = printedQuadraticScalar⁻¹ <;> simp only [h, h', ite_true, ite_false] <;> norm_num

/-- The integer group-ring element acts by ω - ω² on the specified six-dimensional space.
Source: `printedQuadraticScalar_matrix` and `printedQuadraticScalar_inv_matrix`. -/
theorem printedQuadraticCoefficient_matrix :
    (∑ g : PrintedReflectionGroup, (printedQuadraticCoefficient g : ℂ) • printedMatrix g) =
      (skelg34_omega - skelg34_omega ^ 2) • (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
  classical
  simp only [printedQuadraticCoefficient, Int.cast_sub, Int.cast_ite, Int.cast_one,
    Int.cast_zero, sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [printedQuadraticScalar_matrix, printedQuadraticScalar_inv_matrix]

/-- The resulting matrix has square -3 times the identity.
Source: G34 v1.5, Lemma 3.3; ω² + ω + 1 = 0. -/
theorem printedQuadraticCoefficient_matrix_sq :
    (∑ g : PrintedReflectionGroup, (printedQuadraticCoefficient g : ℂ) • printedMatrix g) ^ 2 =
      (-3 : ℂ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
  rw [printedQuadraticCoefficient_matrix, smul_pow, one_pow]
  congr 1
  linear_combination (skelg34_omega ^ 2 - 3 * skelg34_omega + 3) * g34h_omega_sq_add

/-- On the same cover's periods this integral element is skew-adjoint for its intersection
form, before restricting to any primitive factor.
Source: Birkenhake–Lange, §§5.1, 12.1; `b4_groupEnd_adjoint`. -/
theorem printedQuadraticCoefficient_skew {r : ℕ}
    (D : GaloisCurveCover PrintedReflectionGroup r)
    (Q : LinearMap.BilinForm ℤ (b3_periodLattice ℂ D.C))
    (hQ : b3_IsIntersectionForm ℂ Q) (x y : b3_periodLattice ℂ D.C) :
    Q (b4_groupEnd ℂ printedQuadraticCoefficient x) y =
      -Q x (b4_groupEnd ℂ printedQuadraticCoefficient y) := by
  rw [b4_groupEnd_adjoint (Module.finrank_self ℂ) D.holomorphic_action Q hQ]
  simp only [b4_groupEnd, printedQuadraticCoefficient_inverse, neg_smul,
    Finset.sum_neg_distrib, AddMonoidHom.neg_apply, map_neg]

#print axioms printedQuadraticCoefficient_matrix_sq
#print axioms printedQuadraticCoefficient_skew
end HodgeLean.Foundations.Program.G34Native
