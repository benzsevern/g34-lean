module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.FrameExtensionTransportLifts

@[expose] public section

/-! Coordinates comparing any specified open frame with the retained frame atlas. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.SplitFrame
variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
variable {L : AnalyticLine X}
variable {U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))}

/-- The actual unit changing a specified frame into a retained atlas frame.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5. -/
def openFrameUnit (e : Frame L U) (y : ComplexPoint X)
    (W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))
    (hU : W ≤ U) (hy : W ≤ frameOpen L y) :
    ((analyticRing X).obj.obj (Opposite.op W))ˣ :=
  transitionUnit (restrictFrame (homOfLE hU) e)
    (restrictFrame (homOfLE hy) (chosenFrame L y)) W le_rfl

/-- These actual frame units restrict through the fixed ring sheaf maps.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5. -/
theorem openFrameUnit_restrict (e : Frame L U) (y : ComplexPoint X)
    {V W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))}
    (hU : W ≤ U) (hy : W ≤ frameOpen L y) (k : V ≤ W) :
    Units.map ((analyticRing X).obj.map (homOfLE k).op).hom (openFrameUnit e y W hU hy) =
      openFrameUnit e y V (k.trans hU) (k.trans hy) := by
  apply Units.ext
  exact transitionCoefficient_restrict (restrictFrame (homOfLE hU) e)
    (restrictFrame (homOfLE hy) (chosenFrame L y)) le_rfl k

/-- The open-frame coordinates retain the exact atlas transition direction.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5. -/
theorem openFrameUnit_comp (e : Frame L U) (y z : ComplexPoint X)
    (W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))
    (hU : W ≤ U) (hy : W ≤ frameOpen L y) (hz : W ≤ frameOpen L z) :
    openFrameUnit e y W hU hy * atlasTransition L y z W hy hz =
      openFrameUnit e z W hU hz := by
  exact transitionUnit_comp _ _ _ W le_rfl

/-- Additive unit coordinates of a specified open frame.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5. -/
def openFrameSection (e : Frame L U) (y : ComplexPoint X)
    (W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))
    (hU : W ≤ U) (hy : W ≤ frameOpen L y) :
    (kernelSheaf X).obj.obj (Opposite.op W) :=
  @Additive.ofMul (((analyticRing X).obj.obj (Opposite.op W))ˣ) (openFrameUnit e y W hU hy)

/-- Additive frame coordinates restrict on every subordinate open.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5. -/
theorem openFrameSection_restrict (e : Frame L U) (y : ComplexPoint X)
    {V W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))}
    (hU : W ≤ U) (hy : W ≤ frameOpen L y) (k : V ≤ W) :
    (kernelSheaf X).obj.map (homOfLE k).op (openFrameSection e y W hU hy) =
      openFrameSection e y V (k.trans hU) (k.trans hy) := by
  exact congrArg Additive.ofMul (openFrameUnit_restrict e y hU hy k)

/-- Additive coordinates satisfy the retained atlas difference identity.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5. -/
theorem openFrameSection_comp (e : Frame L U) (y z : ComplexPoint X)
    (W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))
    (hU : W ≤ U) (hy : W ≤ frameOpen L y) (hz : W ≤ frameOpen L z) :
    openFrameSection e y W hU hy + transitionSection L y z W hy hz =
      openFrameSection e z W hU hz := by
  exact congrArg Additive.ofMul (openFrameUnit_comp e y z W hU hy hz)

#print axioms openFrameUnit_restrict
#print axioms openFrameUnit_comp
#print axioms openFrameSection_restrict
#print axioms openFrameSection_comp
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.SplitFrame
