module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescentDefs
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.TransitionRestriction

@[expose] public section

/-! # Actual section-coordinate equivalences of analytic module frames -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo
open AnalyticDescent
variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- Evaluate an actual analytic module frame on a subordinate open. -/
def frameComponent {L : AnalyticLine X} {U : Open X} (e : Frame L U)
    (W : Open X) (h : W ≤ U) :
    L.module.val.obj (Opposite.op W) ≃ₗ[Section X W] Section X W :=
  ((SheafOfModules.evaluation ((analyticRing X).over U)
    (Opposite.op (Over.mk (homOfLE h)))).mapIso e).toLinearEquiv

/-- Frame coordinates commute with actual sheaf-module restriction. -/
theorem frameComponent_restrict {L : AnalyticLine X} {U V W : Open X}
    (e : Frame L U) (h : W ≤ U) (k : V ≤ W)
    (s : L.module.val.obj (Opposite.op W)) :
    frameComponent e V (k.trans h) (L.module.val.map (homOfLE k).op s) =
      (analyticRing X).obj.map (homOfLE k).op (frameComponent e W h s) := by
  let g : Over.mk (homOfLE (k.trans h)) ⟶ Over.mk (homOfLE h) :=
    Over.homMk (homOfLE k)
  exact PresheafOfModules.naturality_apply e.hom.val g.op s

/-- Inverse frame coordinates commute with actual sheaf-module restriction. -/
theorem frameComponent_symm_restrict {L : AnalyticLine X} {U V W : Open X}
    (e : Frame L U) (h : W ≤ U) (k : V ≤ W) (a : Section X W) :
    (frameComponent e V (k.trans h)).symm ((analyticRing X).obj.map (homOfLE k).op a) =
      L.module.val.map (homOfLE k).op ((frameComponent e W h).symm a) := by
  let g : Over.mk (homOfLE (k.trans h)) ⟶ Over.mk (homOfLE h) :=
    Over.homMk (homOfLE k)
  exact PresheafOfModules.naturality_apply e.inv.val g.op a

/-- Restricting a frame retains its original coordinate equivalence on subordinate opens. -/
theorem frameComponent_restrictFrame {L : AnalyticLine X} {U V W : Open X}
    (e : Frame L U) (h : W ≤ U) (k : V ≤ W) :
    frameComponent (restrictFrame (homOfLE h) e) V k = frameComponent e V (k.trans h) := rfl

/-- Actual coordinate changes act by their coefficient on every local module section. -/
theorem frameComponent_change {L : AnalyticLine X} {U : Open X} (e f : Frame L U)
    (W : Open X) (h : W ≤ U) (s : L.module.val.obj (Opposite.op W)) :
    frameComponent f W h s =
      transitionCoefficient e f W h * frameComponent e W h s := by
  let E := frameComponent e W h
  let F := frameComponent f W h
  let T := E.symm.trans F
  have ht : ∀ a : Section X W, T a = a * T 1 := by
    intro a
    calc
      T a = T (a • (1 : Section X W)) := by rw [smul_eq_mul, mul_one]
      _ = a • T 1 := T.map_smul a 1
      _ = a * T 1 := rfl
  calc
    F s = T (E s) := by simp only [T, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    _ = E s * T 1 := ht _
    _ = T 1 * E s := mul_comm _ _
    _ = _ := rfl

#print axioms frameComponent_restrict
#print axioms frameComponent_symm_restrict
#print axioms frameComponent_restrictFrame
#print axioms frameComponent_change
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
