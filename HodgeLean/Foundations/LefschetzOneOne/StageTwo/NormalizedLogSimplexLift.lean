module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.FiniteSimplexTopology
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.NormalizedLogPathLift

@[expose] public section

/-! Actual continuous normalized logarithms on every finite singular simplex. -/
noncomputable section
set_option maxHeartbeats 200000
open Convexity Topology
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- Every actual punctured-plane map on a finite singular simplex has a continuous normalized logarithm.
Source: Hatcher, Algebraic Topology, Proposition 1.33; Voisin I, Theorem 11.30. -/
theorem normalizedLog_exists_on_simplex (n : ℕ)
    (u : C(StdSimplex ℝ (Fin (n + 1)), {z : ℂ // z ≠ 0})) :
    ∃ f : C(StdSimplex ℝ (Fin (n + 1)), ℂ), normalizedExpCover ∘ f = u := by
  letI := finiteSimplex_contractible n
  letI := finiteSimplex_locallyPathConnected n
  let b : StdSimplex ℝ (Fin (n + 1)) := StdSimplex.single 0
  obtain ⟨e, he⟩ := normalizedExpCover_isAddQuotient.surjective (u b)
  obtain ⟨f, hf, _⟩ :=
    normalizedExpCover_isAddQuotient.isCoveringMap.existsUnique_continuousMap_lifts u b e he
  exact ⟨f, hf.2⟩

#print axioms normalizedLog_exists_on_simplex
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
