module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.NormalizedLogPathLift

@[expose] public section

/-! A lift-independent normalized logarithmic increment on actual punctured-plane paths. -/
noncomputable section
set_option maxHeartbeats 200000
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The normalized logarithmic increment of an actual punctured-plane path.
Source: Voisin I, Theorem 11.30; Hatcher, Algebraic Topology, §1.3. -/
def normalizedLogIncrement (γ : C(unitInterval, {z : ℂ // z ≠ 0})) : ℂ :=
  normalizedLogPathLift γ 1 - normalizedLogPathLift γ 0

/-- Every actual continuous normalized logarithmic lift computes the specified increment.
Source: Hatcher, Algebraic Topology, Proposition 1.34; Voisin I, Theorem 11.30. -/
theorem normalizedLogIncrement_of_lift
    (γ : C(unitInterval, {z : ℂ // z ≠ 0})) (f : C(unitInterval, ℂ))
    (hf : normalizedExpCover ∘ f = γ) :
    normalizedLogIncrement γ = f 1 - f 0 :=
  normalizedLog_increment_independent (normalizedLogPathLift γ) f
    ((normalizedLogPathLift_lifts γ).trans hf.symm)

#print axioms normalizedLogIncrement
#print axioms normalizedLogIncrement_of_lift
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
