module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

/-! An additive rational coefficient retraction for pointwise singular cochain comparisons. -/
noncomputable section
set_option maxHeartbeats 200000
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- A rational linear retraction of the literal rational inclusion into the complex numbers.
Source: Weibel, An Introduction to Homological Algebra, §2.3, injective divisible coefficients. -/
def rationalComplexRetraction : ℂ →ₗ[ℚ] ℚ :=
  (Algebra.linearMap ℚ ℂ).leftInverse

/-- The pointwise coefficient retraction retains every literal rational value. -/
theorem rationalComplexRetraction_rat (q : ℚ) : rationalComplexRetraction (q : ℂ) = q := by
  change (Algebra.linearMap ℚ ℂ).leftInverse ((Algebra.linearMap ℚ ℂ) q) = q
  exact LinearMap.leftInverse_apply_of_inj
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℂ).injective) q

#print axioms rationalComplexRetraction
#print axioms rationalComplexRetraction_rat
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
