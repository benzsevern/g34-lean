module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.NormalizedLogSimplexLift
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.LogarithmicSimplexValue

@[expose] public section

/-! Literal cancellation of actual logarithmic increments on singular two-simplex edges. -/
noncomputable section
set_option maxHeartbeats 200000
open Convexity
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The actual geometric edge opposite the specified vertex of the two-simplex.
Source: Mathlib StdSimplex.map and SimplexCategory.δ. -/
def triangleEdge (i : Fin 3) : C(StdSimplex ℝ (Fin 2), StdSimplex ℝ (Fin 3)) :=
  ⟨StdSimplex.map i.succAbove, StdSimplex.continuous_map _ _⟩

/-- The normalized logarithmic values on the actual oriented boundary of a two-simplex sum to zero.
Source: Bredon, Sheaf Theory, III.1; Hatcher, Algebraic Topology, Proposition 1.33. -/
theorem logarithmicSimplexValue_triangle {T : Type*} [TopologicalSpace T]
    (u : C(T, {z : ℂ // z ≠ 0})) (σ : C(StdSimplex ℝ (Fin 3), T)) :
    logarithmicSimplexValue u (σ.comp (triangleEdge 0)) -
        logarithmicSimplexValue u (σ.comp (triangleEdge 1)) +
        logarithmicSimplexValue u (σ.comp (triangleEdge 2)) = 0 := by
  obtain ⟨f, hf⟩ := normalizedLog_exists_on_simplex 2 (u.comp σ)
  have h (i : Fin 3) : logarithmicSimplexValue u (σ.comp (triangleEdge i)) =
      rationalComplexRetraction (f (StdSimplex.single (i.succAbove 1))) -
        rationalComplexRetraction (f (StdSimplex.single (i.succAbove 0))) := by
    have he := logarithmicSimplexValue_of_log (u.comp σ) f hf (triangleEdge i)
    change logarithmicSimplexValue u (σ.comp (triangleEdge i)) =
      rationalComplexRetraction (f ((triangleEdge i) (StdSimplex.single 1))) -
        rationalComplexRetraction (f ((triangleEdge i) (StdSimplex.single 0))) at he
    simpa only [triangleEdge, ContinuousMap.coe_mk, StdSimplex.map_single] using he
  rw [h 0, h 1, h 2]
  change (rationalComplexRetraction (f (StdSimplex.single 2)) -
      rationalComplexRetraction (f (StdSimplex.single 1))) -
    (rationalComplexRetraction (f (StdSimplex.single 2)) -
      rationalComplexRetraction (f (StdSimplex.single 0))) +
    (rationalComplexRetraction (f (StdSimplex.single 1)) -
      rationalComplexRetraction (f (StdSimplex.single 0))) = 0
  ring

#print axioms logarithmicSimplexValue_triangle
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
