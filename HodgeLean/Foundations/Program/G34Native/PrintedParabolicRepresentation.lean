module

public import HodgeLean.Foundations.Program.G34Native.PrintedParabolicTuple
public import HodgeLean.Foundations.Program.G34Native.PrintedRationalMatrices

@[expose] public section

/-! # The retained reflection representation over the boundary character field -/
set_option maxHeartbeats 400000
noncomputable section
open Matrix HodgeLean.Papers
namespace HodgeLean.Foundations.Program.G34Native

/-- Change from the ω-coordinate field to the √-3-coordinate field.
Source: G34 v1.5, Appendix A, ω=(-1+√-3)/2. -/
def parabolicFieldChange : ReflectionRational →ₐ[ℚ] ParabolicK :=
  QuadraticAlgebra.lift ⟨g34b_ω, by
    simp only [neg_smul, one_smul, Rat.smul_def, Rat.cast_neg, Rat.cast_one]
    linear_combination parabolic_omega_relation⟩

/-- The character-field embedding evaluates the specified root to the printed complex root.
Source: G34 v1.5, Appendix A; the embedding √-3 ↦ i√3. -/
theorem parabolic_embedding_omega : hp_embed g34b_ω = skelg34_omega := by
  have h : hp_embed QuadraticAlgebra.omega = Complex.I * (Real.sqrt 3 : ℂ) := by
    simp [hp_embed]
  rw [g34b_ω, map_div₀, map_add, map_neg, map_one, map_ofNat, h]
  rfl

/-- Both coefficient conventions evaluate to the same complex number.
Source: the defining evaluation formula for a quadratic algebra. -/
theorem parabolicFieldChange_evaluation (x : ReflectionRational) :
    hp_embed (parabolicFieldChange x) = reflectionRationalEvaluation x := by
  change hp_embed (x.re • (1 : ParabolicK) + x.im • g34b_ω) = _
  simp only [Rat.smul_def, map_add, map_mul, map_ratCast, map_one,
    parabolic_embedding_omega, reflectionRationalEvaluation_apply]
  ring

/-- The original group matrix lifted to K through its retained rational coefficients.
Source: G34 v1.5, Appendix A; `printedMatrix_rational`. -/
def printedParabolicMatrix (g : PrintedReflectionGroup) : Matrix (Fin 6) (Fin 6) ParabolicK :=
  ((printedMatrix_rational g).choose).map parabolicFieldChange

/-- Evaluation recovers the original faithful matrix, not a replacement representation.
Source: `printedMatrix_rational` and `parabolicFieldChange_evaluation`. -/
theorem printedParabolicMatrix_evaluation (g : PrintedReflectionGroup) :
    hp_embed.mapMatrix (printedParabolicMatrix g) = printedMatrix g := by
  have h := (printedMatrix_rational g).choose_spec
  apply Matrix.ext
  intro i j
  change hp_embed (parabolicFieldChange _) = _
  rw [parabolicFieldChange_evaluation]
  exact congrFun (congrFun h i) j

/-- Coefficient evaluation is injective on matrices over K.
Source: injectivity of a field embedding, entry by entry. -/
theorem parabolicMatrixEvaluation_injective : Function.Injective
    (hp_embed.mapMatrix : Matrix (Fin 6) (Fin 6) ParabolicK →+*
      Matrix (Fin 6) (Fin 6) ℂ) := by
  intro A B h
  apply Matrix.ext
  intro i j
  exact hp_embed.injective (congrFun (congrFun h i) j)

/-- The actual finite group's reflection representation over the same field as the cup matrix.
Source: G34 v1.5, Sections 3 and 7, Appendix A; descent through the faithful coefficient map. -/
def printedParabolicRepresentation : PrintedReflectionGroup →* Matrix (Fin 6) (Fin 6) ParabolicK where
  toFun := printedParabolicMatrix
  map_one' := by
    apply parabolicMatrixEvaluation_injective
    rw [printedParabolicMatrix_evaluation, map_one, map_one]
  map_mul' g h := by
    apply parabolicMatrixEvaluation_injective
    rw [map_mul, printedParabolicMatrix_evaluation, printedParabolicMatrix_evaluation,
      printedParabolicMatrix_evaluation, map_mul]

/-- The local system over K evaluates to the retained reflection representation on every sheet.
Source: the definition `printedParabolicRepresentation`. -/
theorem printedParabolicRepresentation_evaluation (g : PrintedReflectionGroup) :
    hp_embed.mapMatrix (printedParabolicRepresentation g) = printedMatrix g :=
  printedParabolicMatrix_evaluation g

/-- The field-level representation remains faithful.
Source: `printedMatrix_injective` and the coefficient comparison. -/
theorem printedParabolicRepresentation_injective : Function.Injective printedParabolicRepresentation := by
  intro g h he
  apply printedMatrix_injective
  rw [← printedParabolicRepresentation_evaluation, ← printedParabolicRepresentation_evaluation, he]

#print axioms parabolic_embedding_omega
#print axioms parabolicFieldChange_evaluation
#print axioms printedParabolicMatrix_evaluation
#print axioms parabolicMatrixEvaluation_injective
#print axioms printedParabolicRepresentation
#print axioms printedParabolicRepresentation_evaluation
#print axioms printedParabolicRepresentation_injective
end HodgeLean.Foundations.Program.G34Native
