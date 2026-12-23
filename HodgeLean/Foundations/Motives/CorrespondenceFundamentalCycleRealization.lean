module

public import HodgeLean.Foundations.Motives.CorrespondenceFundamentalCyclePiece

@[expose] public section

/-! # Fundamental cycle realization for actual product trace
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- The literal generic cycle realizes as the cohomological unit. -/
theorem realize_fundamental_cycle (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] :
    realize X 0 (cycleQuotient X.left (a3i_fundamental X.left)) = cupUnit X := by
  classical
  rw [realize_representative_degree_zero X (TopologicalSpace.dim X.left) rfl]
  exact (cycleClass_single X 0 (genericPoint X.left) (coheight_genericPoint X.left) 1).trans
    (by rw [one_smul, cycleComponentSheafClass_generic]; rfl)

end HodgeLean.Foundations.Motives
