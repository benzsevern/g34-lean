module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.NormalizedLogIncrementIndependent

@[expose] public section

/-! An actual normalized logarithmic lift of every punctured-plane path. -/
noncomputable section
set_option maxHeartbeats 200000
open Topology
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- Lift an actual continuous punctured-plane path through the normalized exponential.
Source: Hatcher, Algebraic Topology, Proposition 1.30; Voisin I, Theorem 11.30. -/
def normalizedLogPathLift (γ : C(unitInterval, {z : ℂ // z ≠ 0})) : C(unitInterval, ℂ) :=
  let e := (normalizedExpCover_isAddQuotient.surjective (γ 0)).choose
  normalizedExpCover_isAddQuotient.isCoveringMap.liftPath γ e
    (normalizedExpCover_isAddQuotient.surjective (γ 0)).choose_spec.symm

/-- The chosen normalized logarithmic lift retains the literal original path.
Source: Mathlib IsCoveringMap.liftPath_lifts. -/
theorem normalizedLogPathLift_lifts (γ : C(unitInterval, {z : ℂ // z ≠ 0})) :
    normalizedExpCover ∘ normalizedLogPathLift γ = γ :=
  normalizedExpCover_isAddQuotient.isCoveringMap.liftPath_lifts γ
    (normalizedExpCover_isAddQuotient.surjective (γ 0)).choose
    (normalizedExpCover_isAddQuotient.surjective (γ 0)).choose_spec.symm

#print axioms normalizedLogPathLift
#print axioms normalizedLogPathLift_lifts
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
