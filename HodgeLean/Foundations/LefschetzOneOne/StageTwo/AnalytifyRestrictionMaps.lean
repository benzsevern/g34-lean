module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalytifyRestriction

@[expose] public section

/-! # Ring maps for the module restriction comparison -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticPullback
universe u
variable {T S : TopCat.{u}}

/-- The ring map obtained by restricting first and then applying inverse image on the slice. -/
def sourceRingMap (f : T ⟶ S)
    {A : TopCat.Sheaf RingCat.{u} S} {B : TopCat.Sheaf RingCat.{u} T}
    (φ : A ⟶ ((TopologicalSpace.Opens.map f).sheafPushforwardContinuous RingCat
      (Opens.grothendieckTopology S) (Opens.grothendieckTopology T)).obj B)
    (U : TopologicalSpace.Opens S) :
    A ⟶ ((Over.star U ⋙ Over.post (TopologicalSpace.Opens.map f)).sheafPushforwardContinuous RingCat
      (Opens.grothendieckTopology S)
      ((Opens.grothendieckTopology T).over ((TopologicalSpace.Opens.map f).obj U))).obj
        (B.over ((TopologicalSpace.Opens.map f).obj U)) :=
  SheafOfModules.pushforwardOver (R := A) U ≫
    ((Over.star U).sheafPushforwardContinuous RingCat (Opens.grothendieckTopology S)
      ((Opens.grothendieckTopology S).over U)).map (overRingMap f φ U)

/-- The ring map obtained by inverse image followed by target-side open restriction. -/
def targetRingMap (f : T ⟶ S)
    {A : TopCat.Sheaf RingCat.{u} S} {B : TopCat.Sheaf RingCat.{u} T}
    (φ : A ⟶ ((TopologicalSpace.Opens.map f).sheafPushforwardContinuous RingCat
      (Opens.grothendieckTopology S) (Opens.grothendieckTopology T)).obj B)
    (U : TopologicalSpace.Opens S) :
    A ⟶ ((TopologicalSpace.Opens.map f ⋙ Over.star ((TopologicalSpace.Opens.map f).obj U)).sheafPushforwardContinuous RingCat
      (Opens.grothendieckTopology S)
      ((Opens.grothendieckTopology T).over ((TopologicalSpace.Opens.map f).obj U))).obj
        (B.over ((TopologicalSpace.Opens.map f).obj U)) :=
  φ ≫ ((TopologicalSpace.Opens.map f).sheafPushforwardContinuous RingCat
    (Opens.grothendieckTopology S) (Opens.grothendieckTopology T)).map
      (SheafOfModules.pushforwardOver (R := B) ((TopologicalSpace.Opens.map f).obj U))

/-- The two ring maps agree after the actual inverse-image product comparison. -/
theorem restrictionRing_coherence (f : T ⟶ S)
    {A : TopCat.Sheaf RingCat.{u} S} {B : TopCat.Sheaf RingCat.{u} T}
    (φ : A ⟶ ((TopologicalSpace.Opens.map f).sheafPushforwardContinuous RingCat
      (Opens.grothendieckTopology S) (Opens.grothendieckTopology T)).obj B)
    (U : TopologicalSpace.Opens S) :
    targetRingMap f φ U ≫
      (Functor.sheafPushforwardContinuousNatTrans (overStarPostIso f U).hom RingCat
        (Opens.grothendieckTopology S)
        ((Opens.grothendieckTopology T).over ((TopologicalSpace.Opens.map f).obj U))).app
          (B.over ((TopologicalSpace.Opens.map f).obj U)) = sourceRingMap f φ U := by
  apply (sheafToPresheaf (Opens.grothendieckTopology S) RingCat).map_injective
  apply NatTrans.ext
  funext W
  let V := W.unop
  change (φ.hom.app (Opposite.op V) ≫
      B.obj.map (prod.snd : (TopologicalSpace.Opens.map f).obj U ⨯
        (TopologicalSpace.Opens.map f).obj V ⟶ (TopologicalSpace.Opens.map f).obj V).op) ≫
      B.obj.map (prodComparison (TopologicalSpace.Opens.map f) U V).op =
    A.obj.map (prod.snd : U ⨯ V ⟶ V).op ≫ φ.hom.app (Opposite.op (U ⨯ V))
  rw [Category.assoc, ← B.obj.map_comp, ← op_comp, prodComparison_snd]
  exact (φ.hom.naturality (prod.snd : U ⨯ V ⟶ V).op).symm

/-- The two right adjoints for module pullback and open restriction are naturally isomorphic. -/
def rightRestrictionIso (f : T ⟶ S)
    {A : TopCat.Sheaf RingCat.{u} S} {B : TopCat.Sheaf RingCat.{u} T}
    (φ : A ⟶ ((TopologicalSpace.Opens.map f).sheafPushforwardContinuous RingCat
      (Opens.grothendieckTopology S) (Opens.grothendieckTopology T)).obj B)
    (U : TopologicalSpace.Opens S) :
    SheafOfModules.pushforward.{u}
        (SheafOfModules.pushforwardOver (R := B) ((TopologicalSpace.Opens.map f).obj U)) ⋙
      SheafOfModules.pushforward.{u} φ ≅
    SheafOfModules.pushforward.{u} (overRingMap f φ U) ⋙
      SheafOfModules.pushforward.{u} (SheafOfModules.pushforwardOver (R := A) U) :=
  SheafOfModules.pushforwardComp φ
      (SheafOfModules.pushforwardOver (R := B) ((TopologicalSpace.Opens.map f).obj U)) ≪≫
    SheafOfModules.pushforwardCongr₂ (φ := targetRingMap f φ U)
      (overStarPostIso f U) (restrictionRing_coherence f φ U) ≪≫
    (SheafOfModules.pushforwardComp (SheafOfModules.pushforwardOver (R := A) U)
      (overRingMap f φ U)).symm

/-- Module pullback commutes with restriction to an inverse-image open. -/
def pullbackOverIso (f : T ⟶ S)
    {A : TopCat.Sheaf RingCat.{u} S} {B : TopCat.Sheaf RingCat.{u} T}
    (φ : A ⟶ ((TopologicalSpace.Opens.map f).sheafPushforwardContinuous RingCat
      (Opens.grothendieckTopology S) (Opens.grothendieckTopology T)).obj B)
    (U : TopologicalSpace.Opens S) :
    SheafOfModules.pullback.{u} φ ⋙
        SheafOfModules.overFunctor.{u} B ((TopologicalSpace.Opens.map f).obj U) ≅
      SheafOfModules.overFunctor.{u} A U ⋙ SheafOfModules.pullback.{u} (overRingMap f φ U) :=
  Adjunction.leftAdjointCompIso
    (SheafOfModules.pullbackPushforwardAdjunction φ)
    (SheafOfModules.overPushforwardOverAdj (R := B) ((TopologicalSpace.Opens.map f).obj U))
    ((SheafOfModules.overPushforwardOverAdj (R := A) U).comp
      (SheafOfModules.pullbackPushforwardAdjunction (overRingMap f φ U)))
    (rightRestrictionIso f φ U)

/-- A local rank-one frame pulls back to a frame on the inverse-image open. -/
def pullbackFrame (f : T ⟶ S)
    {A : TopCat.Sheaf RingCat.{u} S} {B : TopCat.Sheaf RingCat.{u} T}
    (φ : A ⟶ ((TopologicalSpace.Opens.map f).sheafPushforwardContinuous RingCat
      (Opens.grothendieckTopology S) (Opens.grothendieckTopology T)).obj B)
    (U : TopologicalSpace.Opens S) {M : SheafOfModules.{u} A}
    (e : M.over U ≅ SheafOfModules.unit (A.over U)) :
    ((SheafOfModules.pullback.{u} φ).obj M).over ((TopologicalSpace.Opens.map f).obj U) ≅
      SheafOfModules.unit (B.over ((TopologicalSpace.Opens.map f).obj U)) :=
  (pullbackOverIso f φ U).app M ≪≫
    (SheafOfModules.pullback.{u} (overRingMap f φ U)).mapIso e ≪≫ overPullbackUnitIso f φ U

#print axioms pullbackFrame
#print axioms pullbackOverIso
#print axioms rightRestrictionIso
#print axioms restrictionRing_coherence
#print axioms targetRingMap
#print axioms sourceRingMap
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticPullback
