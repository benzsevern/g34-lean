module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.OpenFrameLiftRestriction

@[expose] public section

/-! The actual extension generator changes by the supplied frame transition unit. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.SplitFrame
variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
variable {L : AnalyticLine X}
variable {U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))}

/-- The actual change between two open frames, in the additive unit sheaf.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5. -/
def openFrameChangeSection (e f : Frame L U)
    (W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))) (hU : W ≤ U) :
    (kernelSheaf X).obj.obj (Opposite.op W) :=
  @Additive.ofMul (((analyticRing X).obj.obj (Opposite.op W))ˣ)
    (transitionUnit e f W hU)

/-- Actual open-frame changes commute with restriction of unit sections.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5. -/
theorem openFrameChangeSection_restrict (e f : Frame L U)
    {V W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))}
    (hU : W ≤ U) (k : V ≤ W) :
    (kernelSheaf X).obj.map (homOfLE k).op (openFrameChangeSection e f W hU) =
      openFrameChangeSection e f V (k.trans hU) := by
  exact congrArg Additive.ofMul (transitionUnit_restrict e f hU k)

/-- Changing a specified open frame retains the exact additive transition-unit coordinate.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5. -/
theorem openFrameSection_change (e f : Frame L U) (y : ComplexPoint X)
    (W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))
    (hU : W ≤ U) (hy : W ≤ frameOpen L y) :
    openFrameChangeSection e f W hU + openFrameSection f y W hU hy =
      openFrameSection e y W hU hy := by
  exact congrArg Additive.ofMul
    (transitionUnit_comp (restrictFrame (homOfLE hU) e)
      (restrictFrame (homOfLE hU) f) (restrictFrame (homOfLE hy) (chosenFrame L y)) W le_rfl)

/-- The actual generators of two supplied frames differ by the actual first-to-second unit.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5. -/
theorem openFrameLift_change (F : FrameExtension L) (e f : Frame L U) :
    openFrameLift F e =
      F.inclusion.hom.app (Opposite.op U) (openFrameChangeSection e f U le_rfl) +
        openFrameLift F f := by
  apply TopCat.Sheaf.eq_of_locally_eq' F.middle
    (fun y : ComplexPoint X => U ⊓ frameOpen L y) U
    (fun _ => homOfLE inf_le_left) (frameIntersections_cover L U)
  intro y
  rw [map_add, ← NatTrans.naturality_apply F.inclusion.hom,
    openFrameLift_coordinate F e y _ inf_le_left inf_le_right,
    openFrameLift_coordinate F f y _ inf_le_left inf_le_right]
  rw [openFrameChangeSection_restrict, ← add_assoc, ← map_add, openFrameSection_change]

#print axioms openFrameSection_change
#print axioms openFrameLift_change
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.SplitFrame
