module

public import HodgeLean.Foundations.Program.G34Native.PrintedParabolicRepresentation
public import HodgeLean.Foundations.Program.G34Native.PrintedCoverFamily

@[expose] public section

/-! # Coefficient comparison for the retained cover local systems -/
set_option maxHeartbeats 400000
noncomputable section
open Matrix HodgeLean.Papers
namespace HodgeLean.Foundations.Program.G34Native

/-- Printed root coordinates commute with a field map.
Source: G34 v1.5, Appendix A, the explicit root vectors. -/
theorem parabolic_root_map {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (w : K) (i : Fin 10) (j : Fin 6) :
    f (g34h_root w i j) = g34h_root (f w) i j := by
  fin_cases i <;> fin_cases j <;> simp [g34h_root]

/-- Printed root norms commute with a field map using the same conjugate-root convention.
Source: G34 v1.5, Appendix A, the expression for ⟨vᵢ,vᵢ⟩. -/
theorem parabolic_rootNorm_map {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (w : K) (i : Fin 10) :
    f (g34h_rootNorm w i) = g34h_rootNorm (f w) i := by
  simp only [g34h_rootNorm, map_sum, map_mul, parabolic_root_map, map_sub, map_neg, map_one]

/-- The reflection formula commutes with extension of its coefficient field.
Source: G34 v1.5, Appendix A, the explicit reflection formula. -/
theorem parabolic_reflection_map {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (w : K) (i : Fin 10) :
    (g34h_refl w i).map f = g34h_refl (f w) i := by
  apply Matrix.ext
  intro j k
  simp only [g34h_refl, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, map_sub, map_mul, map_div₀, map_ofNat,
    parabolic_rootNorm_map, parabolic_root_map, map_neg, map_one]
  simp only [Matrix.one_apply, apply_ite f, map_one, map_zero]

/-- Each original group generator has exactly the reflection matrix used in the cup computation.
Source: G34 v1.5, Appendix A; injectivity of the fixed coefficient embedding. -/
theorem printedParabolicRepresentation_generator (i : Fin 10) :
    printedParabolicRepresentation (printedGenerator i) = g34h_refl g34b_ω i := by
  apply parabolicMatrixEvaluation_injective
  rw [printedParabolicRepresentation_evaluation, printedGenerator_matrix]
  change _ = (g34h_refl g34b_ω i).map hp_embed
  rw [parabolic_reflection_map, parabolic_embedding_omega]

/-- The local system at any retained family index, using its own marked monodromy tuple.
Source: G34 v1.5, Sections 3 and 7; the retained cover's root marking. -/
def printedCoverParabolicTuple (s : PrintedCoverIndex) :
    Fin 20 → Matrix (Fin 6) (Fin 6) ParabolicK :=
  pc_tuple printedParabolicRepresentation (printedCover s).root

/-- Evaluation preserves each cover's actual tuple of specified generators.
Source: `printedParabolicRepresentation_evaluation`. -/
theorem printedCoverParabolicTuple_evaluation (s : PrintedCoverIndex) (i : Fin 20) :
    hp_embed.mapMatrix (printedCoverParabolicTuple s i) =
      printedMatrix ((printedCover s).root i) :=
  printedParabolicRepresentation_evaluation _

/-- At the retained base cover, the local system is literally the tuple used for the Gram matrix.
Source: G34 v1.5, Appendix A; `printedCover_base_tuple`. -/
theorem printedCoverParabolicTuple_base :
    printedCoverParabolicTuple printedCoverBase = printedParabolicTuple := by
  funext i
  apply parabolicMatrixEvaluation_injective
  rw [printedCoverParabolicTuple_evaluation]
  change _ = (g34h_tuple g34b_ω i).map hp_embed
  rw [g34h_tuple, parabolic_reflection_map, parabolic_embedding_omega]
  exact congrFun printedCover_base_tuple i

#print axioms parabolic_root_map
#print axioms parabolic_rootNorm_map
#print axioms parabolic_reflection_map
#print axioms printedParabolicRepresentation_generator
#print axioms printedCoverParabolicTuple_evaluation
#print axioms printedCoverParabolicTuple_base
end HodgeLean.Foundations.Program.G34Native
