module

public import HodgeLean.Foundations.Program.G34Native.PrintedRationalMatrices
public import HodgeLean.Foundations.Program.G34Native.PrintedIrreducible
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.Localization.Rat

@[expose] public section

/-! # Rationality and denominator clearing for the reflection character pair -/
set_option maxHeartbeats 400000
noncomputable section
open HodgeLean.Papers
namespace HodgeLean.Foundations.Program.G34Native

/-- Conjugation of the specified primitive cube root.
Source: G34 v1.5, Appendix A, ω̄ = -1 - ω. -/
theorem printedOmega_conjugate : star skelg34_omega = -1 - skelg34_omega := by
  change starRingEnd ℂ skelg34_omega = _
  simp [skelg34_omega, map_div₀]
  rw [map_ofNat]
  ring

/-- The field trace of an element in rational quadratic coordinates is rational.
Source: the trace from ℚ(ω) to ℚ, with ω + ω̄ = -1. -/
theorem reflectionRationalEvaluation_trace (x : ReflectionRational) :
    reflectionRationalEvaluation x + star (reflectionRationalEvaluation x) =
      ((2 * x.re - x.im : ℚ) : ℂ) := by
  rw [reflectionRationalEvaluation_apply]
  simp only [star_add, star_mul, star_ratCast, printedOmega_conjugate,
    Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat]
  ring

/-- The character of the printed reflection representation plus its conjugate is rational.
Source: Serre, Linear Representations of Finite Groups, §6; G34 Appendix A. -/
theorem printedCharacter_pair_rational (g : PrintedReflectionGroup) :
    ∃ q : ℚ, (q : ℂ) =
      LinearMap.trace ℂ (Fin 6 → ℂ) (printedRepresentation g) +
      star (LinearMap.trace ℂ (Fin 6 → ℂ) (printedRepresentation g)) := by
  obtain ⟨M, hM⟩ := printedMatrix_rational g
  refine ⟨∑ i, (2 * (M i i).re - (M i i).im), ?_⟩
  change _ = LinearMap.trace ℂ _ (Matrix.toLin' (printedMatrix g)) +
    star (LinearMap.trace ℂ _ (Matrix.toLin' (printedMatrix g)))
  rw [Matrix.trace_toLin'_eq, ← hM]
  simp only [Matrix.trace, Matrix.diag, RingHom.mapMatrix_apply, Matrix.map_apply, Rat.cast_sum, star_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact (reflectionRationalEvaluation_trace (M i i)).symm

/-- The rational character pair, with no choice of a different representation.
Source: `printedCharacter_pair_rational`; Serre, §6. -/
def printedRationalCharacter (g : PrintedReflectionGroup) : ℚ :=
  (printedCharacter_pair_rational g).choose

/-- The selected rational number evaluates to the original character pair.
Source: `printedCharacter_pair_rational`. -/
theorem printedRationalCharacter_cast (g : PrintedReflectionGroup) :
    (printedRationalCharacter g : ℂ) =
      LinearMap.trace ℂ (Fin 6 → ℂ) (printedRepresentation g) +
      star (LinearMap.trace ℂ (Fin 6 → ℂ) (printedRepresentation g)) :=
  (printedCharacter_pair_rational g).choose_spec

#print axioms printedCharacter_pair_rational
#print axioms printedRationalCharacter_cast
#print axioms printedOmega_conjugate
#print axioms reflectionRationalEvaluation_trace
end HodgeLean.Foundations.Program.G34Native
