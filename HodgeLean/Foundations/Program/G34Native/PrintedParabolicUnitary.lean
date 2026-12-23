module

public import HodgeLean.Foundations.Program.G34Native.PrintedParabolicMonodromy
public import HodgeLean.Foundations.Program.ParabolicCohomologyRoot

@[expose] public section

/-! # Invariance of the fibre form on the whole retained reflection group -/
set_option maxHeartbeats 400000
noncomputable section
open Matrix HodgeLean.Papers
namespace HodgeLean.Foundations.Program.G34Native

/-- The specified coefficient embedding respects the matrix adjoint.
Source: G34 v1.5, Section 7; `hp_embed_star`, entry by entry. -/
theorem parabolicMatrixEvaluation_adjoint (A : Matrix (Fin 6) (Fin 6) ParabolicK) :
    hp_embed.mapMatrix Aᴴ = (hp_embed.mapMatrix A)ᴴ := by
  ext i j
  exact hp_embed_star _

/-- The printed complex matrix group preserves the standard Hermitian form on every sheet.
Source: G34 v1.5, Appendix A, unitary reflections; closure under multiplication. -/
theorem printedMatrix_unitary (g : PrintedReflectionGroup) :
    (printedMatrix g)ᴴ * printedMatrix g = 1 := by
  have hm : printedMatrix g ∈ g34h_G := by
    rw [← SetLike.mem_coe, ← printedMatrix_range]
    exact ⟨g, rfl⟩
  suffices h : ∀ M ∈ g34h_G, Mᴴ * M = 1 from h _ hm
  intro M hm
  induction hm using Submonoid.closure_induction with
  | mem M hM =>
    obtain ⟨i, rfl⟩ := hM
    have h := congrArg (fun A : Matrix (Fin 6) (Fin 6) ParabolicK ↦ hp_embed.mapMatrix A)
      (show (g34h_refl g34b_ω i)ᴴ * g34h_refl g34b_ω i = 1 by
        rw [printedParabolicReflection_adjoint, printedParabolicReflection_square])
    have he : hp_embed.mapMatrix (g34h_refl g34b_ω i) = g34h_refl skelg34_omega i := by
      change (g34h_refl g34b_ω i).map hp_embed = _
      rw [parabolic_reflection_map, parabolic_embedding_omega]
    simpa only [map_mul, map_one, parabolicMatrixEvaluation_adjoint, he] using h
  | one => simp only [Matrix.conjTranspose_one, one_mul]
  | mul A B hA hB ihA ihB =>
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ,
      ihA, one_mul, ihB]

/-- The exact character-field representation preserves the standard fibre form globally.
Source: G34 v1.5, Section 7 and Appendix A; injectivity of coefficient evaluation. -/
theorem printedParabolicRepresentation_unitary (g : PrintedReflectionGroup) :
    (printedParabolicRepresentation g)ᴴ * 1 * printedParabolicRepresentation g = 1 := by
  apply parabolicMatrixEvaluation_injective
  simp only [map_mul, map_one, parabolicMatrixEvaluation_adjoint,
    printedParabolicRepresentation_evaluation, Matrix.mul_one]
  exact printedMatrix_unitary g

/-- Invariance holds on each cover's own tuple throughout the retained component.
Source: G34 v1.5, Sections 7 and 9; `printedParabolicRepresentation_unitary`. -/
theorem printedCoverParabolicTuple_unitary (s : PrintedCoverIndex) (i : Fin 20) :
    (printedCoverParabolicTuple s i)ᴴ * 1 * printedCoverParabolicTuple s i = 1 :=
  printedParabolicRepresentation_unitary _

/-- Each selected cover tuple satisfies the sphere product relation in the group itself.
Source: Völklein, Groups as Galois Groups, Ch. 10; `printedCover_matrix_nielsen`. -/
theorem printedCover_root_product (s : PrintedCoverIndex) :
    (List.ofFn (printedCover s).root).prod = 1 :=
  (printedMatrix_nielsen (printedCover_matrix_nielsen s)).1

#print axioms parabolicMatrixEvaluation_adjoint
#print axioms printedMatrix_unitary
#print axioms printedParabolicRepresentation_unitary
#print axioms printedCoverParabolicTuple_unitary
#print axioms printedCover_root_product
end HodgeLean.Foundations.Program.G34Native
