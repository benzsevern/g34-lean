module

public import HodgeLean.Foundations.Motives.CorrespondencePrincipalCycleClassZero
public import HodgeLean.Foundations.Motives.CorrespondenceRationalRealization

@[expose] public section

/-! # Representative realization for graded correspondence constructions
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- Realization is independent of the chosen total-Chow representative.
Source: Fulton, Intersection Theory, second edition, §19.1, cycle class modulo rational equivalence. -/
theorem realize_representative_aux (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom] (p : ℕ) (a : AlgebraicCycle X.left ℚ) :
    realize X p (cycleQuotient X.left a) = ccm3_cycleClass X p a := by
  refine ((realize_representative_iff_ratAll X p).mpr ?_) a
  apply (cycleClass_ratAll_zero_iff_generators X p).mpr
  intro k w φ hw hφ
  exact principal_cycle_class_zero X p w φ hφ

#print axioms realize_representative_aux


end HodgeLean.Foundations.Motives
