module

public import HodgeLean.Foundations.Program.G34Native.ReflectionOrbitData

@[expose] public section

/-! # Evaluation of the integer reflection certificates -/
set_option maxHeartbeats 400000
noncomputable section
open HodgeLean.Papers
open scoped QuadraticAlgebra
namespace HodgeLean.Foundations.Program.G34Native

/-- Evaluation of Eisenstein integer coordinates at the specified complex cube root.
Source: G34 v1.5, Appendix A. -/
def reflectionEvaluation : ReflectionInteger →+* ℂ :=
  (QuadraticAlgebra.lift ⟨skelg34_omega, by
    simp only [Int.reduceNeg, neg_smul, one_smul]
    linear_combination g34h_omega_sq_add⟩).toRingHom

/-- Evaluation in the two integer coordinates.
Source: the universal evaluation map for the relation ω² + ω + 1 = 0. -/
theorem reflectionEvaluation_apply (x : ReflectionInteger) :
    reflectionEvaluation x = (x.re : ℂ) + (x.im : ℂ) * skelg34_omega := by
  simp [reflectionEvaluation, QuadraticAlgebra.lift, zsmul_eq_mul]

/-- The integer roots evaluate to the roots. Source: G34 v1.5, Appendix A. -/
theorem reflectionEvaluation_root (i : Fin 10) (k : Fin 6) :
    reflectionEvaluation (reflectionIntegerRoot i k) = g34h_root skelg34_omega i k := by
  fin_cases i <;> fin_cases k <;>
    norm_num [reflectionIntegerRoot, g34h_root, reflectionEvaluation_apply] <;> ring

/-- The conjugated integer roots evaluate to the conjugated roots.
Source: G34 v1.5, Appendix A, ω̄ = -1 - ω. -/
theorem reflectionEvaluation_conjugate_root (i : Fin 10) (k : Fin 6) :
    reflectionEvaluation (reflectionIntegerConjugate (reflectionIntegerRoot i k)) =
      g34h_root (-1 - skelg34_omega) i k := by
  fin_cases i <;> fin_cases k <;>
    norm_num [reflectionIntegerRoot, reflectionIntegerConjugate, g34h_root,
      reflectionEvaluation_apply] <;> ring

/-- Clearing the denominator agrees with the actual matrix action.
Source: G34 v1.5, Appendix A, rank-one reflection formula. -/
theorem reflectionEvaluation_numerator (i : Fin 10) (v : Fin 6 → ReflectionInteger)
    (k : Fin 6) :
    reflectionEvaluation (reflectionIntegerNumerator i v k) =
      3 * ((g34h_refl skelg34_omega i).mulVec (fun l ↦ reflectionEvaluation (v l))) k := by
  simp only [reflectionIntegerNumerator, map_sub, map_mul, map_ofNat, map_sum,
    reflectionEvaluation_root, reflectionEvaluation_conjugate_root]
  rw [g34h_refl, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dotProduct]
  rw [g34h_rootNorm_eq_aux _ g34h_omega_sq_add]
  fin_cases i <;> norm_num [map_ofNat] <;> ring

end HodgeLean.Foundations.Program.G34Native
