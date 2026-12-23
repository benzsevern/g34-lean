module

public import HodgeLean.Foundations.Motives.CorrespondenceSupportedPrimeCupRealization
public import HodgeLean.Foundations.Motives.CorrespondenceCycleLinear
public import HodgeLean.Foundations.Motives.CorrespondenceCycleRange

@[expose] public section

/-! # The proper intersection comparison on coefficient-one prime cycles
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- The actual Serre intersection cycle of two properly meeting prime components
realizes as the cup of their actual component classes. -/
theorem prime_intersection_cycleClass (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (p q : ℕ) (x y : X.left) (hx : Order.coheight x = p) (hy : Order.coheight y = q)
    (hxy : a3i_MeetProperly X.left x y) :
    ccm3_cycleClass X (p + q) (a3i_intersectPrime X.left x y) =
      (cupProductOf X).cup (by omega)
        (cycleComponentSheafClass X x hx) (cycleComponentSheafClass X y hy) := by
  exact prime_intersection_realization_from_supported_cup X p q x y hx hy hxy

end HodgeLean.Foundations.Motives
