module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.SplitFrameExtension
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.FrameTransport

@[expose] public section

/-! # Frame changes along an analytic module isomorphism -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.SplitFrame
variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- The unit changing an L-frame into an M-frame transported along the actual module isomorphism. -/
def frameIsoUnit {L M : AnalyticLine X} (h : L.module ≅ M.module) (x y : ComplexPoint X)
    (W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))
    (hx : W ≤ frameOpen L x) (hy : W ≤ frameOpen M y) :
    ((analyticRing X).obj.obj (Opposite.op W))ˣ :=
  transitionUnit (restrictFrame (homOfLE hx) (chosenFrame L x))
    (transportFrame h (restrictFrame (homOfLE hy) (chosenFrame M y))) W le_rfl

/-- Frame-isomorphism units commute with restriction to subordinate opens. -/
theorem frameIsoUnit_restrict {L M : AnalyticLine X} (h : L.module ≅ M.module)
    (x y : ComplexPoint X) {V W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))}
    (hx : W ≤ frameOpen L x) (hy : W ≤ frameOpen M y) (k : V ≤ W) :
    Units.map ((analyticRing X).obj.map (homOfLE k).op).hom (frameIsoUnit h x y W hx hy) =
      frameIsoUnit h x y V (k.trans hx) (k.trans hy) := by
  apply Units.ext
  exact transitionCoefficient_restrict (restrictFrame (homOfLE hx) (chosenFrame L x))
    (transportFrame h (restrictFrame (homOfLE hy) (chosenFrame M y))) le_rfl k

/-- Changing the M-frame composes the isomorphism unit with M's actual atlas transition. -/
theorem frameIsoUnit_comp_right {L M : AnalyticLine X} (h : L.module ≅ M.module)
    (x y z : ComplexPoint X) (W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))
    (hx : W ≤ frameOpen L x) (hy : W ≤ frameOpen M y) (hz : W ≤ frameOpen M z) :
    frameIsoUnit h x y W hx hy * atlasTransition M y z W hy hz =
      frameIsoUnit h x z W hx hz := by
  dsimp only [frameIsoUnit, atlasTransition]
  rw [← transitionUnit_transport h (restrictFrame (homOfLE hy) (chosenFrame M y))
    (restrictFrame (homOfLE hz) (chosenFrame M z)) W le_rfl]
  exact transitionUnit_comp _ _ _ W le_rfl

/-- Changing the L-frame composes its atlas transition with the isomorphism unit. -/
theorem frameIsoUnit_comp_left {L M : AnalyticLine X} (h : L.module ≅ M.module)
    (x y z : ComplexPoint X) (W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))
    (hx : W ≤ frameOpen L x) (hy : W ≤ frameOpen L y) (hz : W ≤ frameOpen M z) :
    atlasTransition L x y W hx hy * frameIsoUnit h y z W hy hz =
      frameIsoUnit h x z W hx hz := by
  exact transitionUnit_comp _ _ _ W le_rfl

/-- The frame-isomorphism unit as a section of the fixed additive kernel sheaf. -/
def frameIsoSection {L M : AnalyticLine X} (h : L.module ≅ M.module) (x y : ComplexPoint X)
    (W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))
    (hx : W ≤ frameOpen L x) (hy : W ≤ frameOpen M y) :
    (kernelSheaf X).obj.obj (Opposite.op W) :=
  @Additive.ofMul (((analyticRing X).obj.obj (Opposite.op W))ˣ) (frameIsoUnit h x y W hx hy)

/-- The additive frame-isomorphism sections commute with actual sheaf restriction. -/
theorem frameIsoSection_restrict {L M : AnalyticLine X} (h : L.module ≅ M.module)
    (x y : ComplexPoint X) {V W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))}
    (hx : W ≤ frameOpen L x) (hy : W ≤ frameOpen M y) (k : V ≤ W) :
    (kernelSheaf X).obj.map (homOfLE k).op (frameIsoSection h x y W hx hy) =
      frameIsoSection h x y V (k.trans hx) (k.trans hy) := by
  exact congrArg Additive.ofMul (frameIsoUnit_restrict h x y hx hy k)

/-- Additive isomorphism sections transform by the target line's atlas transition. -/
theorem frameIsoSection_comp_right {L M : AnalyticLine X} (h : L.module ≅ M.module)
    (x y z : ComplexPoint X) (W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))
    (hx : W ≤ frameOpen L x) (hy : W ≤ frameOpen M y) (hz : W ≤ frameOpen M z) :
    frameIsoSection h x y W hx hy + transitionSection M y z W hy hz =
      frameIsoSection h x z W hx hz := by
  change Additive.ofMul (frameIsoUnit h x y W hx hy * atlasTransition M y z W hy hz) =
    Additive.ofMul (frameIsoUnit h x z W hx hz)
  exact congrArg Additive.ofMul (frameIsoUnit_comp_right h x y z W hx hy hz)

/-- Additive isomorphism sections transform by the source line's atlas transition. -/
theorem frameIsoSection_comp_left {L M : AnalyticLine X} (h : L.module ≅ M.module)
    (x y z : ComplexPoint X) (W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X)))
    (hx : W ≤ frameOpen L x) (hy : W ≤ frameOpen L y) (hz : W ≤ frameOpen M z) :
    transitionSection L x y W hx hy + frameIsoSection h y z W hy hz =
      frameIsoSection h x z W hx hz := by
  change Additive.ofMul (atlasTransition L x y W hx hy * frameIsoUnit h y z W hy hz) =
    Additive.ofMul (frameIsoUnit h x z W hx hz)
  exact congrArg Additive.ofMul (frameIsoUnit_comp_left h x y z W hx hy hz)

#print axioms frameIsoSection_comp_left
#print axioms frameIsoSection_comp_right
#print axioms frameIsoSection_restrict
#print axioms frameIsoUnit_comp_left
#print axioms frameIsoUnit_comp_right
#print axioms frameIsoUnit_restrict
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.SplitFrame
