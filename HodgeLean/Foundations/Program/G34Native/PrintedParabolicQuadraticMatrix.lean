module

public import HodgeLean.Foundations.Program.G34Native.PrintedParabolicRepresentation
public import HodgeLean.Foundations.Program.G34Native.PrintedQuadraticGenerator

@[expose] public section

/-! # The original quadratic numerator over the retained coefficient field -/
set_option maxHeartbeats 400000
noncomputable section
open Matrix HodgeLean.Papers
namespace HodgeLean.Foundations.Program.G34Native

/-- The retained scalar word has the specified coefficient-field matrix.
Source: G34 v1.5, Appendix A; `printedQuadraticScalar_matrix`. -/
theorem printedParabolicQuadraticScalar_matrix :
    printedParabolicRepresentation printedQuadraticScalar =
      g34b_ω • (1 : Matrix (Fin 6) (Fin 6) ParabolicK) := by
  apply parabolicMatrixEvaluation_injective
  rw [printedParabolicRepresentation_evaluation, printedQuadraticScalar_matrix]
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply,
    smul_eq_mul, map_mul, parabolic_embedding_omega, Matrix.one_apply,
    apply_ite hp_embed, map_one, map_zero]

/-- The literal integral quadratic numerator is multiplication by √-3 in the
same coefficient convention used by the factor's J action.
Source: G34 v1.5, Lemma 3.3; `printedQuadraticCoefficient_matrix`. -/
theorem printedParabolicQuadratic_matrix :
    (∑ h : PrintedReflectionGroup, (printedQuadraticCoefficient h : ParabolicK) •
      printedParabolicRepresentation h) =
        (QuadraticAlgebra.omega : ParabolicK) • (1 : Matrix (Fin 6) (Fin 6) ParabolicK) := by
  classical
  have hi : printedQuadraticScalar⁻¹ = printedQuadraticScalar ^ 2 :=
    inv_eq_of_mul_eq_one_left (by rw [← pow_succ, printedQuadraticScalar_cube])
  have hw : g34b_ω - g34b_ω ^ 2 = (QuadraticAlgebra.omega : ParabolicK) := by
    have hs : g34b_ω ^ 2 = -g34b_ω - 1 := by
      linear_combination parabolic_omega_relation
    rw [hs]
    dsimp [g34b_ω]
    ring
  simp only [printedQuadraticCoefficient, Int.cast_sub, Int.cast_ite, Int.cast_one,
    Int.cast_zero, sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hi, map_pow, printedParabolicQuadraticScalar_matrix, smul_pow, one_pow,
    ← sub_smul, hw]

#print axioms printedParabolicQuadraticScalar_matrix
#print axioms printedParabolicQuadratic_matrix
end HodgeLean.Foundations.Program.G34Native
