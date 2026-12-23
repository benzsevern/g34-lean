module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.PullbackRestrictionUnit

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticPullback
universe u

variable {T S : TopCat.{u}} (f : T ⟶ S)
variable {A : TopCat.Sheaf RingCat.{u} S} {B : TopCat.Sheaf RingCat.{u} T}
variable (φ : A ⟶ ((TopologicalSpace.Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology S) (Opens.grothendieckTopology T)).obj B)
variable (U : TopologicalSpace.Opens S)

set_option quotPrecheck false in
set_option hygiene false in
local notation "SheafOfModules.pullbackPushforwardAdjunction" =>
  _root_.SheafOfModules.pullbackPushforwardAdjunction.{u}

local instance framePushforwardIsRightAdjoint :
    (SheafOfModules.pushforward.{u} (F := TopologicalSpace.Opens.map f) φ).IsRightAdjoint := by
  letI : (PresheafOfModules.pushforward.{u} (F := TopologicalSpace.Opens.map f) φ.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := TopologicalSpace.Opens.map f) φ.hom)
  exact (SheafOfModules.PullbackConstruction.adjunction.{u}
    (F := TopologicalSpace.Opens.map f) φ).isRightAdjoint

/-- The mate of a pulled-back frame is its original coordinate followed by the structure-sheaf map.
Source: Mathlib Adjunction.leftAdjointCompIso and pullbackPushforwardAdjunction. -/
theorem pullbackFrame_adjunct {M : SheafOfModules.{u} A}
    (e : M.over U ≅ SheafOfModules.unit (A.over U)) :
    ((SheafOfModules.pullbackPushforwardAdjunction φ).comp
      (SheafOfModules.overPushforwardOverAdj (R := B)
        ((TopologicalSpace.Opens.map f).obj U))).homEquiv _ _
      (pullbackFrame f φ U e).hom =
    (SheafOfModules.overPushforwardOverAdj (R := A) U).homEquiv _ _ e.hom ≫
      (SheafOfModules.pushforward (SheafOfModules.pushforwardOver (R := A) U)).map
        (SheafOfModules.unitToPushforwardObjUnit (overRingMap f φ U)) ≫
      (rightRestrictionIso f φ U).inv.app
        (SheafOfModules.unit (B.over ((TopologicalSpace.Opens.map f).obj U))) := by
  let adjA := SheafOfModules.overPushforwardOverAdj (R := A) U
  let adjB := SheafOfModules.overPushforwardOverAdj (R := B) ((TopologicalSpace.Opens.map f).obj U)
  let ψ := overRingMap f φ U
  letI : (PresheafOfModules.pushforward.{u}
      (F := Over.post (X := U) (TopologicalSpace.Opens.map f)) ψ.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top
        (F := Over.post (X := U) (TopologicalSpace.Opens.map f)) ψ.hom)
  letI : (SheafOfModules.pushforward.{u}
      (F := Over.post (X := U) (TopologicalSpace.Opens.map f)) ψ).IsRightAdjoint :=
    (SheafOfModules.PullbackConstruction.adjunction.{u}
      (F := Over.post (X := U) (TopologicalSpace.Opens.map f)) ψ).isRightAdjoint
  let adjOver := _root_.SheafOfModules.pullbackPushforwardAdjunction.{u}
    (F := Over.post (X := U) (TopologicalSpace.Opens.map f)) ψ
  let unitMap := SheafOfModules.pullbackObjUnitToUnit
    (F := Over.post (X := U) (TopologicalSpace.Opens.map f)) ψ
  let adj := SheafOfModules.pullbackPushforwardAdjunction φ
  let iso := rightRestrictionIso f φ U
  let m := (SheafOfModules.pullback.{u}
    (F := Over.post (X := U) (TopologicalSpace.Opens.map f)) ψ).map e.hom ≫ unitMap
  have h := leftAdjointCompIso_homEquiv adj adjB (adjA.comp adjOver) iso M _ m
  refine h.trans ?_
  have hOver := (adjOver.homEquiv_naturality_left e.hom unitMap).trans
    (congrArg (e.hom ≫ ·)
      (SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
        (F := Over.post (X := U) (TopologicalSpace.Opens.map f)) ψ))
  have hA := adjA.homEquiv_naturality_right e.hom
    (SheafOfModules.unitToPushforwardObjUnit (overRingMap f φ U))
  exact (congrArg (fun t => adjA.homEquiv _ _ t ≫ iso.inv.app _) hOver).trans
    ((congrArg (· ≫ iso.inv.app _) hA).trans (Category.assoc _ _ _))

#print axioms pullbackFrame_adjunct
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticPullback
