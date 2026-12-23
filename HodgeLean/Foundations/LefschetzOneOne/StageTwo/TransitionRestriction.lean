module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.FrameAtlas

@[expose] public section

/-! # Restriction of analytic frame transition coefficients -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo
variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- The coefficient of a frame change commutes with restriction to smaller opens. -/
theorem transitionCoefficient_restrict {L : AnalyticLine X}
    {U V W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))}
    (e f : Frame L U) (h : W ≤ U) (k : V ≤ W) :
    (analyticRing X).obj.map (homOfLE k).op (transitionCoefficient e f W h) =
      transitionCoefficient e f V (k.trans h) := by
  let g : Over.mk (homOfLE (k.trans h)) ⟶ Over.mk (homOfLE h) :=
    Over.homMk (homOfLE k)
  have hn := PresheafOfModules.naturality_apply (frameTransition e f).hom.val g.op
    (1 : (analyticRing X).obj.obj (Opposite.op W))
  symm at hn
  change (analyticRing X).obj.map (homOfLE k).op (transitionCoefficient e f W h) =
    (frameTransition e f).hom.val.app (Opposite.op (Over.mk (homOfLE (k.trans h))))
      ((analyticRing X).obj.map (homOfLE k).op (1 : (analyticRing X).obj.obj (Opposite.op W))) at hn
  simpa only [map_one, transitionCoefficient] using hn

/-- Restriction carries the invertible transition coefficient to the same unit on the smaller open. -/
theorem transitionUnit_restrict {L : AnalyticLine X}
    {U V W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))}
    (e f : Frame L U) (h : W ≤ U) (k : V ≤ W) :
    Units.map ((analyticRing X).obj.map (homOfLE k).op).hom (transitionUnit e f W h) =
      transitionUnit e f V (k.trans h) := by
  apply Units.ext
  exact transitionCoefficient_restrict e f h k

/-- Evaluating a restricted frame change uses the original frame component on that open. -/
theorem transitionCoefficient_restrictFrame {L : AnalyticLine X}
    {U V W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))}
    (e f : Frame L U) (h : W ≤ U) (k : V ≤ W) :
    transitionCoefficient (restrictFrame (homOfLE h) e) (restrictFrame (homOfLE h) f) V k =
      transitionCoefficient e f V (k.trans h) := by
  rfl

/-- The chosen atlas transition units form a system compatible with sheaf restriction. -/
theorem atlasTransition_restrict (L : AnalyticLine X) (x y : ComplexPoint X)
    {V W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))}
    (hx : W ≤ frameOpen L x) (hy : W ≤ frameOpen L y) (k : V ≤ W) :
    Units.map ((analyticRing X).obj.map (homOfLE k).op).hom
        (atlasTransition L x y W hx hy) =
      atlasTransition L x y V (k.trans hx) (k.trans hy) := by
  apply Units.ext
  exact transitionCoefficient_restrict
    (restrictFrame (homOfLE hx) (chosenFrame L x))
    (restrictFrame (homOfLE hy) (chosenFrame L y)) le_rfl k

#print axioms atlasTransition_restrict
#print axioms transitionCoefficient_restrictFrame
#print axioms transitionUnit_restrict
#print axioms transitionCoefficient_restrict
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
