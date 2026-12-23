module

public import HodgeLean.Foundations.Motives.CorrespondenceGraphCylinderClass

@[expose] public section

/-! # Original graph-cylinder class at a specified output codimension
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Classical
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The original multiplicity-one graph-cylinder formula retains a specified
equality of output codimensions.
Source: Fulton, Intersection Theory, §§8.3 and 19.1. -/
theorem graph_cylinder_cycleClass_indexed (X Y : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (nX nY : ℕ) (hX : dim X.left = nX) (hY : dim Y.left = nY)
    (f : X ⟶ Y) (p : ℕ) (x : X.left) (hx : Order.coheight x = p)
    (r : ℕ) (hr : nY + p = r) :
    ccm3_cycleClass (gagam_product X Y) r
      (Function.locallyFinsuppWithin.single ((a2_graph f).left x) (1 : ℚ)) =
      (cupProductOf (gagam_product X Y)).cup (by omega)
        (ccm3_cycleClass (gagam_product X Y) nY (a2_graphCorr f))
        (homPullback (X := X) (Y := gagam_product X Y)
          (CartesianMonoidalCategory.fst X Y) (2 * p) (cycleComponentSheafClass X x hx)) := by
  subst r
  exact graph_cylinder_cycleClass X Y nX nY hX hY f p x hx

end HodgeLean.Foundations.Motives
