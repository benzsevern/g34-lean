module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.FrameComponents
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticMatchingSheaf

@[expose] public section

/-! # Coordinates of actual analytic sections in a supplied frame cover -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent
variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]

/-- Coordinate changes between frames originally defined on different opens. -/
theorem frameComponent_change_on {L : AnalyticLine X} {U V : Open X}
    (e : Frame L U) (f : Frame L V) (W : Open X) (he : W ≤ U) (hf : W ≤ V)
    (s : L.module.val.obj (Opposite.op W)) :
    frameComponent f W hf s =
      transitionCoefficient (restrictFrame (homOfLE he) e) (restrictFrame (homOfLE hf) f) W le_rfl *
        frameComponent e W he s :=
  frameComponent_change (restrictFrame (homOfLE he) e) (restrictFrame (homOfLE hf) f) W le_rfl s

variable {L : AnalyticLine X} (c : Cocycle X) (e : ∀ i : c.I, Frame L (c.opens i))
    (ht : ∀ i j W (hi : W ≤ c.opens i) (hj : W ≤ c.opens j),
      transitionUnit (restrictFrame (homOfLE hi) (e i))
        (restrictFrame (homOfLE hj) (e j)) W le_rfl = c.value i j W hi hj)
include ht

/-- Actual frame coordinates of a global module section form matching sections. -/
def sectionCoordinates (U : Open X) (s : L.module.val.obj (Opposite.op U)) : Matching c U where
  value i := frameComponent (e i) (U ⊓ c.opens i) inf_le_right
    (L.module.val.map (homOfLE inf_le_left).op s)
  compatible i j := by
    rw [← frameComponent_restrict, ← frameComponent_restrict]
    have hmap {V W : Open X} (h : V ≤ W) (k : W ≤ U) :
        L.module.val.map (homOfLE h).op (L.module.val.map (homOfLE k).op s) =
          L.module.val.map (homOfLE (h.trans k)).op s := by
      rw [← PresheafOfModules.map_comp_apply]
      rfl
    rw [hmap, hmap]
    have hu := congrArg Units.val (ht i j (U ⊓ c.opens i ⊓ c.opens j)
      (inf_le_left.trans inf_le_right) inf_le_right)
    rw [← hu]
    exact frameComponent_change_on (e i) (e j) _ _ _ _

/-- The matching coordinates of an actual section commute with restriction. -/
theorem sectionCoordinates_restrict {U V : Open X} (h : V ≤ U)
    (s : L.module.val.obj (Opposite.op U)) :
    Matching.restrict h (sectionCoordinates c e ht U s) =
      sectionCoordinates c e ht V (L.module.val.map (homOfLE h).op s) := by
  apply Matching.ext
  intro i
  change (analyticRing X).obj.map _ (frameComponent (e i) _ _ _) = frameComponent (e i) _ _ _
  rw [← frameComponent_restrict]
  congr 1
  rw [← PresheafOfModules.map_comp_apply, ← PresheafOfModules.map_comp_apply]
  congr 1

/-- A matching coordinate on a chart gives an actual local module section. -/
def matchingLocal (U : Open X) (s : Matching c U) (i : c.I) :
    L.module.val.obj (Opposite.op (U ⊓ c.opens i)) :=
  (frameComponent (e i) (U ⊓ c.opens i) inf_le_right).symm (s.value i)

omit ht in
/-- The chart section associated to a matching coordinate restricts through the inverse frame. -/
theorem matchingLocal_restrict (U : Open X) (s : Matching c U) (i : c.I)
    (V : Open X) (k : V ≤ U ⊓ c.opens i) :
    L.module.val.map (homOfLE k).op (matchingLocal c e U s i) =
      (frameComponent (e i) V (k.trans inf_le_right)).symm
        ((analyticRing X).obj.map (homOfLE k).op (s.value i)) := by
  exact (frameComponent_symm_restrict (e i) inf_le_right k (s.value i)).symm

/-- The actual chart sections recovered from matching coordinates agree on overlaps. -/
theorem matchingLocal_compatible (U : Open X) (s : Matching c U) :
    TopCat.Presheaf.IsCompatible
      ((SheafOfModules.toSheaf (analyticRing X)).obj L.module).obj
      (fun i : c.I ↦ U ⊓ c.opens i) (matchingLocal c e U s) := by
  intro i j
  let V := (U ⊓ c.opens i) ⊓ (U ⊓ c.opens j)
  have hU : V ≤ U := inf_le_left.trans inf_le_left
  have hi : V ≤ c.opens i := inf_le_left.trans inf_le_right
  have hj : V ≤ c.opens j := inf_le_right.trans inf_le_right
  change L.module.val.map (homOfLE (inf_le_left : V ≤ _)).op (matchingLocal c e U s i) =
    L.module.val.map (homOfLE (inf_le_right : V ≤ _)).op (matchingLocal c e U s j)
  rw [matchingLocal_restrict, matchingLocal_restrict]
  apply (frameComponent (e j) V hj).injective
  rw [LinearEquiv.apply_symm_apply, frameComponent_change_on (e i) (e j) V hi hj,
    LinearEquiv.apply_symm_apply]
  have hu := congrArg Units.val (ht i j V hi hj)
  calc
    _ = (c.value i j V hi hj : Section X V) *
        (analyticRing X).obj.map (homOfLE (le_inf hU hi)).op (s.value i) :=
      congrArg (fun a : Section X V ↦ a * _) hu
    _ = _ := (Matching.compatible_on s i j V hU hi hj).symm

#print axioms frameComponent_change_on
#print axioms sectionCoordinates_restrict
#print axioms matchingLocal_restrict
#print axioms matchingLocal_compatible
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticDescent
