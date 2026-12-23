module

public import HodgeLean.Foundations.Program.G34Native.PrintedIrreducible

@[expose] public section

/-! # The rank-one reflection factor in the rational primitive projector -/
set_option maxHeartbeats 400000
noncomputable section
open HodgeLean.Papers
namespace HodgeLean.Foundations.Program.G34Native

/-- The rank-one factor `1-s₀` acting in the actual printed representation.
Source: G34 v1.5, Appendix A; Serre, Linear Representations of Finite Groups, §6. -/
def printedRankOneOperator : Module.End ℂ (Fin 6 → ℂ) :=
  1 - printedRepresentation (printedGenerator 0)

/-- The selected reflection is an involution in the actual printed group.
Source: G34 v1.5, Appendix A; faithfulness and `g34h_refl_sq`. -/
theorem printedGenerator_sq (i : Fin 10) : printedGenerator i ^ 2 = 1 := by
  apply printedMatrix_injective
  rw [map_pow, map_one, printedGenerator_matrix, pow_two]
  exact g34h_refl_sq _ g34h_omega_sq_add i

/-- The rank-one factor has integral normalization two before character selection.
Source: `(1-s)² = 2(1-s)` for an involution; Serre, §6. -/
theorem printedRankOneOperator_sq :
    printedRankOneOperator ^ 2 = (2 : ℂ) • printedRankOneOperator := by
  have hs : (printedRepresentation (printedGenerator 0)) ^ 2 = 1 := by
    rw [← map_pow, printedGenerator_sq, map_one]
  dsimp [printedRankOneOperator]
  calc (1 - printedRepresentation (printedGenerator 0)) ^ 2 =
      1 - 2 * printedRepresentation (printedGenerator 0) +
        printedRepresentation (printedGenerator 0) ^ 2 := by noncomm_ring
    _ = (2 : ℂ) • (1 - printedRepresentation (printedGenerator 0)) := by
      rw [hs]
      rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
      noncomm_ring

/-- The factor has rank one on the printed six-dimensional representation.
Source: G34 v1.5, proof of Lemma 9.1; `g34h_rank_refl_sub_one`. -/
theorem printedRankOneOperator_rank :
    Module.finrank ℂ (LinearMap.range printedRankOneOperator) = 1 := by
  have he : printedRankOneOperator =
      -Matrix.toLin' (g34h_refl skelg34_omega 0 - 1) := by
    apply LinearMap.ext
    intro x
    funext k
    simp only [printedRankOneOperator, LinearMap.sub_apply, Module.End.one_apply,
      printedRepresentation_apply, printedGenerator_matrix, LinearMap.neg_apply,
      Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.neg_apply]
    ring
  rw [he, LinearMap.range_neg]
  exact g34h_rank_refl_sub_one _ g34h_omega_sq_add 0

/-- Multiplying a normalized central selector by an involution's factor keeps an
explicit normalization. This identity applies in the integral group ring and on periods.
Source: Serre, Linear Representations of Finite Groups, §6, rational idempotents. -/
theorem centralSelector_reflection_square {A : Type*} [Ring A]
    (e s : A) (N : ℕ) (he : e * e = N • e) (hs : s * s = 1)
    (hc : e * s = s * e) :
    (e * (1 - s)) * (e * (1 - s)) = (2 * N) • (e * (1 - s)) := by
  have hce : (1 - s) * e = e * (1 - s) := by
    rw [sub_mul, mul_sub, one_mul, mul_one, hc]
  calc
    (e * (1 - s)) * (e * (1 - s)) = (e * e) * ((1 - s) * (1 - s)) := by
      rw [mul_assoc, ← mul_assoc (1 - s), hce]
      noncomm_ring
    _ = (N • e) * ((1 - s) + (1 - s)) := by
      rw [he]
      congr 1
      calc (1 - s) * (1 - s) = 1 - s - s + s * s := by noncomm_ring
        _ = (1 - s) + (1 - s) := by rw [hs]; noncomm_ring
    _ = (2 * N) • (e * (1 - s)) := by
      simp only [smul_mul_assoc, mul_add, mul_nsmul, two_nsmul, mul_comm 2 N]

#print axioms printedRankOneOperator_sq
#print axioms printedRankOneOperator_rank
#print axioms centralSelector_reflection_square
end HodgeLean.Foundations.Program.G34Native
