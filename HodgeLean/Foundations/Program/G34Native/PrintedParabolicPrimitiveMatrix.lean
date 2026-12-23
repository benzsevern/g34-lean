module

public import HodgeLean.Foundations.Program.G34Native.PrintedPrimitiveNumerator
public import HodgeLean.Foundations.Program.G34Native.PrintedParabolicRepresentation

@[expose] public section

/-! # The original primitive numerator in the retained coefficient field -/
set_option maxHeartbeats 400000
noncomputable section
open Matrix
namespace HodgeLean.Foundations.Program.G34Native

/-- The exact primitive numerator matrix descends to the original coefficient field,
with the original character denominator and group order.
Source: Serre, Linear Representations of Finite Groups, §6;
G34 v1.5, Lemma 9.1 and Appendix A. -/
theorem printedParabolicPrimitive_matrix :
    (∑ h : PrintedReflectionGroup, (printedPrimitiveCoefficient h : ParabolicK) •
      printedParabolicRepresentation h) =
        ((printedCharacterDenominator : ParabolicK) *
          (Fintype.card PrintedReflectionGroup : ParabolicK)) •
            (1 - printedParabolicRepresentation (printedGenerator 0)) := by
  apply parabolicMatrixEvaluation_injective
  have hs (c : ParabolicK) (M : Matrix (Fin 6) (Fin 6) ParabolicK) :
      (c • M).map hp_embed = hp_embed c • M.map hp_embed := by
    ext i j
    exact map_mul hp_embed c (M i j)
  have hm (h : PrintedReflectionGroup) :
      (printedParabolicRepresentation h).map hp_embed = printedMatrix h :=
    printedParabolicRepresentation_evaluation h
  have hd : (1 - printedParabolicRepresentation (printedGenerator 0)).map hp_embed =
      1 - printedMatrix (printedGenerator 0) := by
    change hp_embed.mapMatrix (1 - printedParabolicRepresentation (printedGenerator 0)) = _
    rw [map_sub, map_one, printedParabolicRepresentation_evaluation]
  simp only [map_sum, RingHom.mapMatrix_apply, hs, hd, hm, map_mul,
    map_natCast, map_intCast]
  apply Matrix.toLin'.injective
  simp only [map_sum, map_smul, map_sub, Matrix.toLin'_one]
  convert printedPrimitiveCoefficient_on_printed using 1
  · apply Finset.sum_congr rfl
    intro h _
    rfl
  · rfl

#print axioms printedParabolicPrimitive_matrix
end HodgeLean.Foundations.Program.G34Native
