module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.OpenFrameLift

@[expose] public section

/-! Restriction of the actual generator selected by a specified analytic frame. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.SplitFrame
variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
variable {L : AnalyticLine X}
variable {U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))}

/-- The generator specified by an open frame has its actual atlas coordinate on every common subordinate open.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5. -/
theorem openFrameLift_coordinate (F : FrameExtension L) (e : Frame L U)
    (y : ComplexPoint X) (V : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))
    (hU : V ≤ U) (hy : V ≤ frameOpen L y) :
    F.middle.obj.map (homOfLE hU).op (openFrameLift F e) =
      F.inclusion.hom.app (Opposite.op V) (openFrameSection e y V hU hy) +
      F.middle.obj.map (homOfLE hy).op (F.lift y) := by
  have heq : (homOfLE hU).op =
      (homOfLE (inf_le_left : U ⊓ frameOpen L y ≤ U)).op ≫
        (homOfLE (le_inf hU hy)).op := Subsingleton.elim _ _
  rw [heq, Functor.map_comp, ConcreteCategory.comp_apply, openFrameLift_on,
    openFrameLiftLocal_restrict]

/-- Restricting a supplied frame restricts its actual glued integer generator.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5. -/
theorem openFrameLift_restrict (F : FrameExtension L) (e : Frame L U)
    {V : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))} (k : V ≤ U) :
    F.middle.obj.map (homOfLE k).op (openFrameLift F e) =
      openFrameLift F (restrictFrame (homOfLE k) e) := by
  apply TopCat.Sheaf.eq_of_locally_eq' F.middle
    (fun y : ComplexPoint X => V ⊓ frameOpen L y) V
    (fun _ => homOfLE inf_le_left) (frameIntersections_cover L V)
  intro y
  rw [supplied_map_comp, openFrameLift_coordinate, openFrameLift_on]
  rfl

#print axioms openFrameLift_coordinate
#print axioms openFrameLift_restrict
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.SplitFrame
