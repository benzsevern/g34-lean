module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.LogarithmicSimplexValue
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

@[expose] public section

noncomputable section
open Convexity
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- A fixed nonzero rotation provides an actual normalized logarithm wherever the rotated coordinate avoids the branch cut.
Source: Voisin I, Theorem 11.30; Mathlib Complex.exp_log. -/
def rotatedNormalizedLog {T : Type*} [TopologicalSpace T]
    (u : C(T, {z : ℂ // z ≠ 0})) (r : ℂ)
    (h : ∀ t, r * (u t).val ∈ Complex.slitPlane) : C(T, ℂ) where
  toFun t := (Complex.log (r * (u t).val) - Complex.log r) /
    (2 * Real.pi * Complex.I)
  continuous_toFun := by
    apply Continuous.div_const
    apply Continuous.sub _ continuous_const
    exact (continuous_const.mul (continuous_subtype_val.comp u.continuous)).clog h

/-- The rotated branch is a lift of the original coordinate, with the rotation removed literally.
Source: Voisin I, Theorem 11.30; Mathlib Complex.exp_sub. -/
theorem rotatedNormalizedLog_lifts {T : Type*} [TopologicalSpace T]
    (u : C(T, {z : ℂ // z ≠ 0})) (r : ℂ) (hr : r ≠ 0)
    (h : ∀ t, r * (u t).val ∈ Complex.slitPlane) :
    normalizedExpCover ∘ rotatedNormalizedLog u r h = u := by
  funext t
  apply Subtype.ext
  change Complex.exp ((2 * Real.pi * Complex.I) *
    ((Complex.log (r * (u t).val) - Complex.log r) / (2 * Real.pi * Complex.I))) = _
  have hd : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [mul_div_cancel₀ _ hd, Complex.exp_sub,
    Complex.exp_log (mul_ne_zero hr (u t).property), Complex.exp_log hr]
  exact mul_div_cancel_left₀ _ hr

/-- Rotated branch logarithms compute the actual simplex value by endpoint differences.
Source: Bredon, Sheaf Theory, III.1; Voisin I, Theorem 11.31. -/
theorem logarithmicSimplexValue_rotated {T : Type*} [TopologicalSpace T]
    (u : C(T, {z : ℂ // z ≠ 0})) (r : ℂ) (hr : r ≠ 0)
    (h : ∀ t, r * (u t).val ∈ Complex.slitPlane)
    (σ : C(StdSimplex ℝ (Fin 2), T)) :
    logarithmicSimplexValue u σ = rationalComplexRetraction
      ((Complex.log (r * (u (σ (StdSimplex.single 1))).val) -
        Complex.log (r * (u (σ (StdSimplex.single 0))).val)) /
          (2 * Real.pi * Complex.I)) := by
  rw [logarithmicSimplexValue_of_log u (rotatedNormalizedLog u r h)
    (rotatedNormalizedLog_lifts u r hr h) σ, ← map_sub]
  congr 1
  dsimp only [rotatedNormalizedLog, ContinuousMap.coe_mk]
  ring

#print axioms rotatedNormalizedLog_lifts
#print axioms logarithmicSimplexValue_rotated
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
