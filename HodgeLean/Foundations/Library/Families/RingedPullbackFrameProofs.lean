module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.PullbackFrameAdjunction
public import HodgeLean.Foundations.LefschetzOneOne.GagaLocalFrameStalk

@[expose] public section

noncomputable section

universe u

open CategoryTheory Opposite TopologicalSpace
open HodgeLean.Foundations.LefschetzOneOne
open HodgeLean.Foundations.LefschetzOneOne.StageTwo.AnalyticPullback

namespace HodgeLean.Foundations.Library.Families.RingedPullbackFrameProofs

/-- The pushforward along a continuous map of a morphism of ring sheaves has a left adjoint.
Source: Mathlib `SheafOfModules.PullbackConstruction.adjunction`. -/
instance pushforwardIsRightAdjoint {T S : TopCat.{u}} (f : T ⟶ S)
    {A : TopCat.Sheaf RingCat.{u} S} {B : TopCat.Sheaf RingCat.{u} T}
    (φ : A ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
      (Opens.grothendieckTopology S) (Opens.grothendieckTopology T)).obj B) :
    (SheafOfModules.pushforward.{u} (F := Opens.map f) φ).IsRightAdjoint := by
  let : (PresheafOfModules.pushforward.{u} (F := Opens.map f) φ.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := Opens.map f) φ.hom)
  exact (SheafOfModules.PullbackConstruction.adjunction.{u} (F := Opens.map f) φ).isRightAdjoint

set_option maxHeartbeats 400000 in
/-- R2(a)(i). In the pullback of a frame along a morphism of ringed spaces `(f, φ)`, the coordinate
of the pullback (adjunction unit) of a section `m` on `V ≤ U` is `φ` of the coordinate of `m`.
Source: Stacks Project, Tag 01BH and Tag 0094 (pullback of modules and of sections along a morphism
of ringed spaces; `f^* 𝒪_U = 𝒪_{f⁻¹U}` sends `1` to `1`), citation not checked against the text. -/
theorem localSheafFrameCoordinate_pullbackFrame_aux {T S : TopCat.{u}} (f : T ⟶ S)
    {A : TopCat.Sheaf RingCat.{u} S} {B : TopCat.Sheaf RingCat.{u} T}
    (φ : A ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
      (Opens.grothendieckTopology S) (Opens.grothendieckTopology T)).obj B)
    {U : Opens S} {M : SheafOfModules.{u} A} (e : M.over U ≅ SheafOfModules.unit (A.over U))
    (V : Opens S) (hV : V ≤ U) (m : M.val.obj (op V)) :
    localSheafFrameCoordinate (pullbackFrame f φ U e) ((Opens.map f).obj V)
        ((Opens.map f).monotone hV)
        ((((SheafOfModules.pullbackPushforwardAdjunction.{u} φ).unit.app M).val.app (op V)) m) =
      φ.hom.app (op V) (localSheafFrameCoordinate e V hV m) := by
  let U' : Opens T := (Opens.map f).obj U
  let W : Opens T := (Opens.map f).obj V
  have hW : W ≤ U' := (Opens.map f).monotone hV
  let P := (SheafOfModules.pullback.{u} φ).obj M
  let x : P.val.obj (op W) :=
    (((SheafOfModules.pullbackPushforwardAdjunction.{u} φ).unit.app M).val.app (op V)) m
  let cW := (Over.forgetAdjStar U').counit.app W
  let cV := (Over.forgetAdjStar U).counit.app V
  let Z : Over U' := (Over.star U').obj W
  let ZA : Over U := (Over.star U).obj V
  let κ := (overStarPostIso f U).inv.app V
  have H : (pullbackFrame f φ U e).hom.val.app (op Z) (P.val.map cW.op x) =
      (SheafOfModules.unit (B.over U')).val.map κ.op
        (φ.hom.app (op ZA.left) (e.hom.val.app (op ZA) (M.val.map cV.op m))) :=
    congrArg (fun g ↦ g.val.app (op V) m) (pullbackFrame_adjunct f φ U e)
  let Y : Over U' := Over.mk (homOfLE hW)
  let YA : Over U := Over.mk (homOfLE hV)
  let j : Y ⟶ Z := Over.homMk (Limits.prod.lift (homOfLE hW) (𝟙 W)) (Subsingleton.elim _ _)
  let jA : YA ⟶ ZA := Over.homMk (Limits.prod.lift (homOfLE hV) (𝟙 V)) (Subsingleton.elim _ _)
  have e1 : (P.over U').val.map j.op (P.val.map cW.op x) = x := by
    change (P.val.presheaf.map cW.op ≫ P.val.presheaf.map j.left.op) x = x
    rw [← Functor.map_comp, ← op_comp, show j.left ≫ cW = 𝟙 W from Subsingleton.elim _ _]
    exact (congrArg (fun g : P.val.presheaf.obj (op W) ⟶ P.val.presheaf.obj (op W) ↦ g x)
      (P.val.presheaf.map_id (op W))).trans rfl
  have e2 : (M.over U).val.map jA.op (M.val.map cV.op m) = m := by
    change (M.val.presheaf.map cV.op ≫ M.val.presheaf.map jA.left.op) m = m
    rw [← Functor.map_comp, ← op_comp, show jA.left ≫ cV = 𝟙 V from Subsingleton.elim _ _]
    exact (congrArg (fun g : M.val.presheaf.obj (op V) ⟶ M.val.presheaf.obj (op V) ↦ g m)
      (M.val.presheaf.map_id (op V))).trans rfl
  have nF := PresheafOfModules.naturality_apply (pullbackFrame f φ U e).hom.val j.op
    (P.val.map cW.op x)
  have nE := PresheafOfModules.naturality_apply e.hom.val jA.op (M.val.map cV.op m)
  rw [e1] at nF
  rw [e2] at nE
  let y := e.hom.val.app (op ZA) (M.val.map cV.op m)
  have nφ : φ.hom.app (op V) (A.obj.map jA.left.op y) =
      B.obj.map ((Opens.map f).map jA.left).op (φ.hom.app (op ZA.left) y) :=
    ConcreteCategory.congr_hom (φ.hom.naturality jA.left.op) y
  change (pullbackFrame f φ U e).hom.val.app (op Y) x = φ.hom.app (op V) (e.hom.val.app (op YA) m)
  rw [nF, nE, H]
  change B.obj.map j.left.op (B.obj.map κ.left.op (φ.hom.app (op ZA.left) y)) =
    φ.hom.app (op V) (A.obj.map jA.left.op y)
  rw [nφ]
  change (B.obj.map κ.left.op ≫ B.obj.map j.left.op) (φ.hom.app (op ZA.left) y) = _
  rw [← Functor.map_comp, ← op_comp,
    show j.left ≫ κ.left = (Opens.map f).map jA.left from Subsingleton.elim _ _]

end HodgeLean.Foundations.Library.Families.RingedPullbackFrameProofs

end

#print axioms HodgeLean.Foundations.Library.Families.RingedPullbackFrameProofs.localSheafFrameCoordinate_pullbackFrame_aux
