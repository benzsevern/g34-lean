module

public import HodgeLean.Foundations.Program.G34Native.PrintedIntegralCoxeter
public import HodgeLean.Foundations.Program.G34Native.PrintedReflectionGroup

@[expose] public section

/-! # The quadratic scalar retained as a word in the printed group -/
set_option maxHeartbeats 400000
noncomputable section
open HodgeLean.Papers
open scoped QuadraticAlgebra
namespace HodgeLean.Foundations.Program.G34Native

/-- Evaluation of the integral numerator agrees with three times the actual reflection.
Source: G34 v1.5, Appendix A, reflection formula. -/
theorem printedReflectionNumerator_evaluation (i : Fin 10) :
    reflectionEvaluation.mapMatrix (printedReflectionNumerator i) =
      (3 : ℂ) • g34h_refl skelg34_omega i := by
  ext k l
  change reflectionEvaluation (printedReflectionNumerator i k l) = _
  simp only [printedReflectionNumerator, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply, map_sub, map_mul, map_ofNat,
    reflectionEvaluation_root, reflectionEvaluation_conjugate_root]
  rw [g34h_refl, g34h_rootNorm_eq_aux _ g34h_omega_sq_add]
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Matrix.vecMulVec_apply]
  fin_cases i <;> norm_num [Matrix.one_apply, map_ofNat] <;> split_ifs <;> norm_num <;> ring

/-- A fixed six-letter group word corresponding to the integral certificate.
Source: the ten G34 v1.5, Appendix A generators. -/
def printedCoxeter : PrintedReflectionGroup :=
  printedGenerator 0 * printedGenerator 1 * printedGenerator 2 *
    printedGenerator 6 * printedGenerator 8 * printedGenerator 9

/-- The denominator of the six-letter word is exactly retained under evaluation.
Source: `printedReflectionNumerator_evaluation`. -/
theorem printedIntegralCoxeter_evaluation :
    reflectionEvaluation.mapMatrix printedIntegralCoxeter =
      (3 ^ 6 : ℂ) • printedMatrix printedCoxeter := by
  simp only [printedIntegralCoxeter, map_mul, printedReflectionNumerator_evaluation,
    printedCoxeter, printedGenerator_matrix]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  norm_num

/-- The specified word has fifth power equal to the scalar -ω in the actual matrix group.
Source: the exact integer certificate `printedIntegralCoxeter_fifth`. -/
theorem printedCoxeter_fifth :
    printedMatrix (printedCoxeter ^ 5) = -skelg34_omega • (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
  have h := congrArg (reflectionEvaluation.mapMatrix) printedIntegralCoxeter_fifth
  rw [map_pow, printedIntegralCoxeter_evaluation, smul_pow] at h
  have hr : reflectionEvaluation.mapMatrix
      ((3 ^ 30 : ReflectionInteger) • Matrix.scalar (Fin 6) (⟨0, -1⟩ : ReflectionInteger)) =
      (3 ^ 30 : ℂ) • (-skelg34_omega • (1 : Matrix (Fin 6) (Fin 6) ℂ)) := by
    ext k l
    change reflectionEvaluation
      (((3 ^ 30 : ReflectionInteger) • Matrix.scalar (Fin 6)
        (⟨0, -1⟩ : ReflectionInteger)) k l) = _
    simp only [Matrix.smul_apply, smul_eq_mul, map_mul, map_pow, map_ofNat,
      Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> norm_num [reflectionEvaluation_apply]
  rw [hr] at h
  have hc : ((3 ^ 6 : ℂ) ^ 5) = (3 ^ 30 : ℂ) := by norm_num
  rw [hc] at h
  rw [map_pow]
  ext i j
  have he := congrFun (congrFun h i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at he
  exact mul_left_cancel₀ (by norm_num : (3 ^ 30 : ℂ) ≠ 0) he

#print axioms printedReflectionNumerator_evaluation
#print axioms printedIntegralCoxeter_evaluation
#print axioms printedCoxeter_fifth
end HodgeLean.Foundations.Program.G34Native
