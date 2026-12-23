module

public import HodgeLean.Foundations.Program.G34Native.PrintedCoxeterScalar

@[expose] public section

/-! # The rational quadratic field of the printed matrices -/
set_option maxHeartbeats 400000
noncomputable section
open HodgeLean.Papers
namespace HodgeLean.Foundations.Program.G34Native

/-- Rational coordinates with the same quadratic relation as the printed root of unity.
Source: G34 v1.5, Appendix A. -/
abbrev ReflectionRational := QuadraticAlgebra ℚ (-1) (-1)

/-- Evaluation at the specified root, retaining rational coordinates.
Source: G34 v1.5, Appendix A; the relation ω² + ω + 1 = 0. -/
def reflectionRationalEvaluation : ReflectionRational →ₐ[ℚ] ℂ :=
  QuadraticAlgebra.lift ⟨skelg34_omega, by
    simp only [neg_smul, one_smul, Rat.smul_def, Rat.cast_neg, Rat.cast_one]
    linear_combination g34h_omega_sq_add⟩

/-- The two-coordinate evaluation formula.
Source: the universal property of a quadratic algebra. -/
theorem reflectionRationalEvaluation_apply (x : ReflectionRational) :
    reflectionRationalEvaluation x = (x.re : ℂ) + (x.im : ℂ) * skelg34_omega := by
  simp [reflectionRationalEvaluation, QuadraticAlgebra.lift, Rat.smul_def]

/-- All printed reflections have rational quadratic coordinates, including the denominator 3.
Source: G34 v1.5, Appendix A; `printedReflectionNumerator_evaluation`. -/
theorem printedReflection_rational (i : Fin 10) :
    ∃ M : Matrix (Fin 6) (Fin 6) ReflectionRational,
      reflectionRationalEvaluation.toRingHom.mapMatrix M = g34h_refl skelg34_omega i := by
  refine ⟨fun k l ↦ ⟨((printedReflectionNumerator i k l).re : ℚ) / 3,
    ((printedReflectionNumerator i k l).im : ℚ) / 3⟩, ?_⟩
  ext k l
  have he := congrFun (congrFun (printedReflectionNumerator_evaluation i) k) l
  change reflectionEvaluation (printedReflectionNumerator i k l) = 3 * _ at he
  change reflectionRationalEvaluation _ = _
  rw [reflectionRationalEvaluation_apply]
  simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat]
  rw [reflectionEvaluation_apply] at he
  linear_combination he / 3

/-- Every matrix of the actual generated group is defined over the rational quadratic algebra.
Source: G34 v1.5, Appendix A; closure of matrices over a subring under multiplication. -/
theorem printedMatrix_rational (g : PrintedReflectionGroup) :
    ∃ M : Matrix (Fin 6) (Fin 6) ReflectionRational,
      reflectionRationalEvaluation.toRingHom.mapMatrix M = printedMatrix g := by
  have hg : printedMatrix g ∈ g34h_G := by
    change printedMatrix g ∈ (g34h_G : Set (Matrix (Fin 6) (Fin 6) ℂ))
    rw [← printedMatrix_range]
    exact ⟨g, rfl⟩
  have hall : ∀ X : Matrix (Fin 6) (Fin 6) ℂ, X ∈ g34h_G →
      ∃ M : Matrix (Fin 6) (Fin 6) ReflectionRational,
        reflectionRationalEvaluation.toRingHom.mapMatrix M = X := by
    intro X hX
    induction hX using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact printedReflection_rational i
    | one => exact ⟨1, map_one _⟩
    | mul x y hx hy ihx ihy =>
      obtain ⟨A, rfl⟩ := ihx
      obtain ⟨B, rfl⟩ := ihy
      exact ⟨A * B, map_mul _ _ _⟩
  exact hall _ hg

#print axioms printedReflection_rational
#print axioms printedMatrix_rational
#print axioms reflectionRationalEvaluation_apply
end HodgeLean.Foundations.Program.G34Native
