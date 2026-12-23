module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.NormalizedLogIncrement
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.RationalNormalizedWinding

@[expose] public section

/-! Literal rational values of normalized logarithmic path increments. -/
noncomputable section
set_option maxHeartbeats 200000
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- The rational normalized logarithmic increment of an actual punctured-plane path.
Source: Voisin I, Theorem 11.31; Bredon, Sheaf Theory, III.1. -/
def rationalLogIncrement (γ : C(unitInterval, {z : ℂ // z ≠ 0})) : ℚ :=
  rationalComplexRetraction (normalizedLogIncrement γ)

/-- Every actual continuous normalized logarithm computes the literal rational path increment.
Source: Voisin I, Theorem 11.31; Bredon, Sheaf Theory, III.1. -/
theorem rationalLogIncrement_of_lift
    (γ : C(unitInterval, {z : ℂ // z ≠ 0})) (f : C(unitInterval, ℂ))
    (hf : normalizedExpCover ∘ f = γ) :
    rationalLogIncrement γ = rationalComplexRetraction (f 1) - rationalComplexRetraction (f 0) := by
  rw [rationalLogIncrement, normalizedLogIncrement_of_lift γ f hf, map_sub]

/-- The actual rational logarithmic path value on a based loop is its literal integral winding.
Source: Voisin I, Theorems 11.30–11.31. -/
theorem rationalLogIncrement_loop
    (γ : Path (normalizedExpCover 0) (normalizedExpCover 0)) :
    rationalLogIncrement γ = ((normalizedExpWindingIso (.of (.mk γ))).toAdd : ℚ) := by
  exact (rationalLogIncrement_of_lift γ (normalizedLogPathLift γ)
    (normalizedLogPathLift_lifts γ)).trans
      (rationalNormalizedWinding_lift γ (normalizedLogPathLift γ)
        (normalizedLogPathLift_lifts γ))

#print axioms rationalLogIncrement_loop
#print axioms rationalLogIncrement
#print axioms rationalLogIncrement_of_lift
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
