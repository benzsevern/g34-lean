module

public import HodgeLean.Adapters.LefschetzOneOneAlgebraicAbelian11Normalization
public import HodgeLean.Adapters.HolomorphicPeriodsComparisonProofs

@[expose] public section

/-! # The actual inverse of the normalized rational cup comparison
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

/-- The original singular-to-field comparison inverts the normalized rational cup comparison in every degree. -/
theorem singularToFieldCohomology_cupComparison (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (n : ℕ) (a : HQ X n) :
    singularToFieldCohomology ℚ X n (cupComparison X n a) = a := by
  rw [bh11_cupComparison_eq_raw]
  exact singularToFieldCohomology_rationalCohomologyLinearEquivSingular X n (HQ.linearEquiv X n a)

end HodgeLean.Foundations.Motives
