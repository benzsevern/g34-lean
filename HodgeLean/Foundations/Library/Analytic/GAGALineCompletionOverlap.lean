module

public import HodgeLean.Foundations.Library.Analytic.GAGALineCompletionLocalMap
import HodgeLean.Foundations.Library.Families.RingedPullbackFrame

/-! # Transition of analytic section coordinates in a line completion -/

public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory
open Opposite TopologicalSpace
open HodgeLean.Foundations.Analytic
open HodgeLean.Foundations.Curves.Picard.LineBundles
open HodgeLean.Foundations.LefschetzOneOne
open HodgeLean.Foundations.Library.Families.RingedPullbackFrame

namespace HodgeLean.Foundations.Library.Analytic.GAGALineCompletion

variable {X : Over (Spec ↧ℂ)} [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
  {L : Line X.left}

private abbrev algebraicFrame (i : AffineFrame L) :
    L.module.over (L.frameCover.opens i.center) ≅
      SheafOfModules.unit (X.left.ringCatSheaf.over (L.frameCover.opens i.center)) :=
  frameOver (L.trivial i.center).choose_spec.2.some

private abbrev analyticFrame (i : AffineFrame L) :
    ((analytifyModules X).obj L.module).over (analyticOpen X (L.frameCover.opens i.center)) ≅
      SheafOfModules.unit ((analyticRing X).over (analyticOpen X (L.frameCover.opens i.center))) :=
  StageTwo.AnalyticPullback.pullbackFrame (analyticToZariski X) (analytificationRingMap X)
    (L.frameCover.opens i.center) (algebraicFrame i)

private theorem analyticFrame_restrict_eval (i : AffineFrame L)
    (s : ((analytifyModules X).obj L.module).val.obj (op ⊤))
    (V : X.left.Opens) (hV : V ≤ (i.base : X.left.Opens)) (x : analyticOpen X V) :
    (show (f4_analytification X).atlas.holSubring (analyticOpen X V : Set (ComplexPoint X)) from
      localSheafFrameCoordinate (analyticFrame i) (analyticOpen X V)
        ((Opens.map (analyticToZariski X)).monotone (hV.trans i.subordinate))
        (((analytifyModules X).obj L.module).val.map (homOfLE le_top).op s)).val x =
      analyticCoefficient i s ⟨x.val, hV x.property⟩ := by
  let W := analyticOpen X V
  let U := analyticOpen X i.base
  let M := (analytifyModules X).obj L.module
  let hWU : W ≤ U := (Opens.map (analyticToZariski X)).monotone hV
  let hU := (Opens.map (analyticToZariski X)).monotone i.subordinate
  let t := M.val.map (homOfLE (le_top : U ≤ ⊤)).op s
  have hrestrict : M.val.presheaf.map (homOfLE hWU).op t =
      M.val.map (homOfLE (le_top : W ≤ ⊤)).op s := by
    exact (PresheafOfModules.map_comp_apply M.val (homOfLE (le_top : U ≤ ⊤)).op
      (homOfLE hWU).op s).symm
  have h := localSheafFrameCoordinate_restrict (analyticFrame i) U W hU
    (hWU.trans hU) hWU t
  rw [hrestrict] at h
  exact congrArg (fun f : (f4_analytification X).atlas.holSubring
    (W : Set (ComplexPoint X)) ↦ f.val x) h

set_option maxHeartbeats 400000 in
/-- The coefficients in two actual analytic frames transform by the evaluation of the
algebraic transition on the overlap.
Source: Serre, GAGA (1956), §2, no. 9, extension of scalars. -/
theorem analyticCoefficient_overlap (i j : AffineFrame L)
    (s : ((analytifyModules X).obj L.module).val.obj (op ⊤))
    (x : analyticOpen X ((i.base : X.left.Opens) ⊓ j.base)) :
    analyticCoefficient j s ⟨x.val, x.property.2⟩ =
      Point.evaluate ((i.base : X.left.Opens) ⊓ j.base)
        (L.frameCover.cocycle.value i.center j.center _
          (inf_le_left.trans i.subordinate) (inf_le_right.trans j.subordinate)) x.val *
      analyticCoefficient i s ⟨x.val, x.property.1⟩ := by
  let V : X.left.Opens := (i.base : X.left.Opens) ⊓ j.base
  let W := analyticOpen X V
  let f := analyticToZariski X
  let φ := analytificationRingMap X
  letI : (SheafOfModules.pushforward.{0} (F := Opens.map f) φ).IsRightAdjoint :=
    HodgeLean.Foundations.Library.Families.RingedPullbackFrameProofs.pushforwardIsRightAdjoint f φ
  let hi : V ≤ L.frameCover.opens i.center := inf_le_left.trans i.subordinate
  let hj : V ≤ L.frameCover.opens j.center := inf_le_right.trans j.subordinate
  let g : Γ(X.left, V) := L.frameCover.cocycle.value i.center j.center V hi hj
  let m := (L.frameCover.coordinate i.center V hi).symm 1
  let v : ((analytifyModules X).obj L.module).val.obj (op W) :=
    (((SheafOfModules.pullbackPushforwardAdjunction.{0} (F := Opens.map f) φ).unit.app
      L.module).val.app (op V)) m
  let n := ((analytifyModules X).obj L.module).val.map (homOfLE (le_top : W ≤ ⊤)).op s
  let H := (f4_analytification X).atlas.holSubring (W : Set (ComplexPoint X))
  let b : H := regularToHolomorphic X V g
  let ci := localSheafFrameCoordinate (analyticFrame i) W ((Opens.map f).monotone hi)
  let cj := localSheafFrameCoordinate (analyticFrame j) W ((Opens.map f).monotone hj)
  have hm : L.frameCover.coordinate i.center V hi m = 1 :=
    LinearEquiv.apply_symm_apply _ _
  have hmi : (show H from ci v) = 1 := by
    have h := localSheafFrameCoordinate_pullbackFrame f φ (algebraicFrame i) V hi m
    change (show H from ci v) =
      regularToHolomorphic X V (L.frameCover.coordinate i.center V hi m) at h
    rw [hm, map_one] at h
    exact h
  have hmj : (show H from cj v) = b := by
    have h := localSheafFrameCoordinate_pullbackFrame f φ (algebraicFrame j) V hj m
    change (show H from cj v) =
      regularToHolomorphic X V (L.frameCover.coordinate j.center V hj m) at h
    rw [L.frameCover.coordinate_change i.center j.center V hi hj, hm, mul_one] at h
    exact h
  let a : (analyticRing X).obj.obj (op W) := ci n
  have hn : a • v = n := by
    apply ci.injective
    rw [map_smul]
    change (show H from ci n) * (show H from ci v) = (show H from ci n)
    rw [hmi, mul_one]
  have hchange : (show H from cj n) = b * (show H from ci n) := calc
    (show H from cj n) = (show H from cj (a • v)) :=
      congrArg (fun t ↦ (show H from cj t)) hn.symm
    _ = (show H from ci n) * (show H from cj v) := map_smul cj a v
    _ = b * (show H from ci n) := by rw [hmj, mul_comm]
  have hpoint := congrArg (fun u : H ↦ u.val x) hchange
  change (show H from cj n).val x = Point.evaluate V g x.val * (show H from ci n).val x at hpoint
  have hci : (show H from ci n).val x = analyticCoefficient i s ⟨x.val, x.property.1⟩ :=
    analyticFrame_restrict_eval i s V inf_le_left x
  have hcj : (show H from cj n).val x = analyticCoefficient j s ⟨x.val, x.property.2⟩ :=
    analyticFrame_restrict_eval j s V inf_le_right x
  exact hcj.symm.trans (hpoint.trans (congrArg (Point.evaluate V g x.val * ·) hci))

end HodgeLean.Foundations.Library.Analytic.GAGALineCompletion

#print axioms HodgeLean.Foundations.Library.Analytic.GAGALineCompletion.analyticCoefficient_overlap
