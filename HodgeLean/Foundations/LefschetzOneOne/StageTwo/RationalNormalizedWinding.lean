module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.NormalizedWindingLift
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.RationalComplexRetraction

@[expose] public section

/-! Literal rational coefficients in normalized logarithmic winding evaluation. -/
noncomputable section
set_option maxHeartbeats 200000
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- Pointwise rational logarithmic coboundaries retain the exact integral winding coefficient.
Source: Voisin, Hodge Theory and Complex Algebraic Geometry I, Theorems 11.30–11.31. -/
theorem rationalNormalizedWinding_lift
    (γ : Path (normalizedExpCover 0) (normalizedExpCover 0))
    (f : C(unitInterval, ℂ)) (hf : normalizedExpCover ∘ f = γ) :
    rationalComplexRetraction (f 1) - rationalComplexRetraction (f 0) =
      ((normalizedExpWindingIso (.of (.mk γ))).toAdd : ℚ) := by
  rw [← map_sub, ← normalizedExpWinding_lift γ f hf]
  simpa using rationalComplexRetraction_rat
    (((normalizedExpWindingIso (.of (.mk γ))).toAdd : ℤ) : ℚ)

#print axioms rationalNormalizedWinding_lift
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
