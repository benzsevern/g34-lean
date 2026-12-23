module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.RationalLogIncrement
public import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex

@[expose] public section

/-! Actual rational logarithmic values on oriented singular one-simplices. -/
noncomputable section
set_option maxHeartbeats 200000
open Convexity
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo
variable {T : Type*} [TopologicalSpace T]

/-- Evaluate an actual continuous unit along an oriented one-simplex by its rational normalized logarithmic increment.
Source: Bredon, Sheaf Theory, III.1; Voisin I, Theorem 11.31. -/
def logarithmicSimplexValue (u : C(T, {z : ℂ // z ≠ 0}))
    (σ : C(StdSimplex ℝ (Fin 2), T)) : ℚ :=
  rationalLogIncrement (u.comp (σ.comp (toContinuousMap StdSimplex.homeomorphI.symm)))

/-- An actual continuous normalized logarithm makes the simplex value its literal endpoint coboundary, in vertex-one minus vertex-zero order.
Source: Bredon, Sheaf Theory, III.1; Voisin I, Theorem 11.31. -/
theorem logarithmicSimplexValue_of_log
    (u : C(T, {z : ℂ // z ≠ 0})) (f : C(T, ℂ))
    (hf : normalizedExpCover ∘ f = u) (σ : C(StdSimplex ℝ (Fin 2), T)) :
    logarithmicSimplexValue u σ =
      rationalComplexRetraction (f (σ (StdSimplex.single 1))) -
        rationalComplexRetraction (f (σ (StdSimplex.single 0))) := by
  let p := σ.comp (toContinuousMap StdSimplex.homeomorphI.symm)
  have h : normalizedExpCover ∘ (f.comp p) = u.comp p := by
    funext t
    exact congrFun hf (p t)
  have he := rationalLogIncrement_of_lift (u.comp p) (f.comp p) h
  change logarithmicSimplexValue u σ =
    rationalComplexRetraction (f (σ (StdSimplex.homeomorphI.symm 1))) -
      rationalComplexRetraction (f (σ (StdSimplex.homeomorphI.symm 0))) at he
  simpa only [StdSimplex.homeomorphI_symm_one, StdSimplex.homeomorphI_symm_zero] using he

#print axioms logarithmicSimplexValue_of_log
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
