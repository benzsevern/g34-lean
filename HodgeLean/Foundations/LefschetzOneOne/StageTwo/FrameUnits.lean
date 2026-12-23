module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.Frames

@[expose] public section

/-! # Units obtained from analytic frame changes

The inverse coefficient comes from reversing the two actual frames.
-/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo
variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

namespace FrameUnits
end FrameUnits
open FrameUnits

theorem FrameUnits.coefficient_mul {L : AnalyticLine X}
    {U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))}
    (e f g : Frame L U)
    (W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))) (h : W ≤ U) :
    transitionCoefficient e f W h * transitionCoefficient f g W h =
      transitionCoefficient e g W h := by
  let T := Opposite.op (Over.mk (homOfLE h))
  have hc : (frameTransition e f).hom ≫ (frameTransition f g).hom =
      (frameTransition e g).hom := by simp [frameTransition]
  have he := congrArg (fun k ↦ k.val.app T
    (1 : (analyticRing X).obj.obj (Opposite.op W))) hc
  change (frameTransition f g).hom.val.app T
    ((frameTransition e f).hom.val.app T (1 : (analyticRing X).obj.obj (Opposite.op W))) =
      (frameTransition e g).hom.val.app T (1 : (analyticRing X).obj.obj (Opposite.op W)) at he
  have hs := ((frameTransition f g).hom.val.app T).hom.map_smul
    (transitionCoefficient e f W h) (1 : (analyticRing X).obj.obj (Opposite.op W))
  simp only [smul_eq_mul, mul_one] at hs
  exact hs.symm.trans he

/-- Actual holomorphic transition units extracted from two frames on a common open.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5. -/
def transitionUnit {L : AnalyticLine X}
    {U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))}
    (e f : Frame L U)
    (W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))) (h : W ≤ U) :
    ((analyticRing X).obj.obj (Opposite.op W))ˣ where
  val := transitionCoefficient e f W h
  inv := transitionCoefficient f e W h
  val_inv := by
    rw [coefficient_mul]
    simp [transitionCoefficient, frameTransition]
  inv_val := by
    rw [coefficient_mul]
    simp [transitionCoefficient, frameTransition]

example {L : AnalyticLine X}
    {U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))}
    (e f : Frame L U)
    (W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))) (h : W ≤ U) :
    (transitionUnit e f W h).val * (transitionUnit f e W h).val = 1 :=
  (transitionUnit e f W h).val_inv

/-- Coordinate changes compose in the order dictated by the three frames.
Source: Hartshorne, Algebraic Geometry, III, Exercise 4.5. -/
theorem transitionUnit_comp {L : AnalyticLine X}
    {U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))}
    (e f g : Frame L U)
    (W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))) (h : W ≤ U) :
    transitionUnit e f W h * transitionUnit f g W h = transitionUnit e g W h := by
  apply Units.ext
  exact coefficient_mul e f g W h

example {L : AnalyticLine X}
    {U : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))}
    (e f : Frame L U)
    (W : TopologicalSpace.Opens (TopCat.of (ComplexPoint X))) (h : W ≤ U) :
    transitionUnit e f W h * transitionUnit f e W h = 1 := by
  apply Units.ext
  exact (transitionUnit e f W h).val_inv

end HodgeLean.Foundations.LefschetzOneOne.StageTwo
