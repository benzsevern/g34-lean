module

public import HodgeLean.Foundations.DolbeaultCurve3

@[expose] public section

/-! # Hodge classes on curve targets
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- Every rational degree-two class on a smooth projective integral curve is Hodge. -/
theorem hodgeClasses_one_eq_top_of_dimension_one (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (hX : TopologicalSpace.dim X.left = 1) : Hdg^1(X; ℚ) = ⊤ := by
  letI : SmoothOfRelativeDimension 1 X.hom := by
    rw [← hX]
    infer_instance
  apply spec_hodgeClasses_eq_top_of_hodgeFiltration X 1
  apply spec_hodgeFiltration_eq_top_of_subsingleton X 1 2
  intro q hq
  obtain rfl : q = 0 := by omega
  exact HodgeLean.Foundations.spec_subsingleton_hypercohomology_two_of_curve X

end HodgeLean.Foundations.Motives
