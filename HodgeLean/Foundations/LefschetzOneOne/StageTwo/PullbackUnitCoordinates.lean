module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

@[expose] public section

/-! Actual scalar coordinates of pulled-back structure-module endomorphisms. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo
universe v₁ v₂ u₁ u₂ u
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
variable {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
variable [Functor.IsContinuous F J K]
variable (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)
variable [(SheafOfModules.pushforward.{u} φ).IsRightAdjoint] [F.Final]

/-- The actual pulled-back structure-module endomorphism, using the canonical pullback unit isomorphism.
Source: Serre, GAGA, §2; Mathlib SheafOfModules.pullbackObjUnitToUnit. -/
def pullbackUnitEndomorphism (f : SheafOfModules.unit S ⟶ SheafOfModules.unit S) :
    SheafOfModules.unit R ⟶ SheafOfModules.unit R :=
  (asIso (SheafOfModules.pullbackObjUnitToUnit φ)).inv ≫
    (SheafOfModules.pullback.{u} φ).map f ≫
      (asIso (SheafOfModules.pullbackObjUnitToUnit φ)).hom

/-- The canonical unit comparison retains the actual square for each pulled-back scalar endomorphism.
Source: Serre, GAGA, §2; Mathlib Adjunction.homEquiv_naturality_left_square. -/
theorem pullbackUnitEndomorphism_square (f : SheafOfModules.unit S ⟶ SheafOfModules.unit S) :
    f ≫ SheafOfModules.unitToPushforwardObjUnit φ =
      SheafOfModules.unitToPushforwardObjUnit φ ≫
        (SheafOfModules.pushforward.{u} φ).map (pullbackUnitEndomorphism φ f) := by
  have hs : (SheafOfModules.pullback.{u} φ).map f ≫
      SheafOfModules.pullbackObjUnitToUnit φ =
      SheafOfModules.pullbackObjUnitToUnit φ ≫ pullbackUnitEndomorphism φ f := by
    change (SheafOfModules.pullback.{u} φ).map f ≫
      (asIso (SheafOfModules.pullbackObjUnitToUnit φ)).hom =
      (asIso (SheafOfModules.pullbackObjUnitToUnit φ)).hom ≫
        pullbackUnitEndomorphism φ f
    simp only [pullbackUnitEndomorphism, Iso.hom_inv_id_assoc]
  have h := (SheafOfModules.pullbackPushforwardAdjunction.{u} φ).homEquiv_naturality_left_square
    f (SheafOfModules.pullbackObjUnitToUnit φ) (SheafOfModules.pullbackObjUnitToUnit φ)
    (pullbackUnitEndomorphism φ f) hs
  simpa only [SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit] using h

/-- The pulled-back scalar coordinate is the literal image of the original coordinate under the ringed-space map.
Source: Serre, GAGA, §2; Mathlib SheafOfModules.unitToPushforwardObjUnit_val_app_apply. -/
theorem pullbackUnitEndomorphism_coordinate
    (f : SheafOfModules.unit S ⟶ SheafOfModules.unit S) (X : C) :
    (pullbackUnitEndomorphism φ f).val.app (Opposite.op (F.obj X)) (1 : R.obj.obj (Opposite.op (F.obj X))) =
      φ.hom.app (Opposite.op X) (f.val.app (Opposite.op X) (1 : S.obj.obj (Opposite.op X))) := by
  have h := congrArg (fun m : SheafOfModules.unit S ⟶
      (SheafOfModules.pushforward.{u} φ).obj (SheafOfModules.unit R) =>
        m.val.app (Opposite.op X) (1 : S.obj.obj (Opposite.op X))) (pullbackUnitEndomorphism_square φ f)
  change φ.hom.app (Opposite.op X) (f.val.app (Opposite.op X) (1 : S.obj.obj (Opposite.op X))) =
    (pullbackUnitEndomorphism φ f).val.app (Opposite.op (F.obj X))
      (φ.hom.app (Opposite.op X) (1 : S.obj.obj (Opposite.op X))) at h
  rw [(φ.hom.app (Opposite.op X)).hom.map_one] at h
  exact h.symm

#print axioms pullbackUnitEndomorphism_square
#print axioms pullbackUnitEndomorphism_coordinate
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
