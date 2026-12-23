module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.PullbackUnitCoordinates

@[expose] public section

/-! Actual section coordinates in frames pulled through a ringed-site morphism. -/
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

/-- The actual pulled-back section morphism, using the canonical identification of structure modules.
Source: Serre, GAGA, §2; Mathlib SheafOfModules.pullbackObjUnitToUnit. -/
def pullbackSectionHom {M : SheafOfModules.{u} S} (m : SheafOfModules.unit S ⟶ M) :
    SheafOfModules.unit R ⟶ (SheafOfModules.pullback.{u} φ).obj M :=
  (asIso (SheafOfModules.pullbackObjUnitToUnit φ)).inv ≫
    (SheafOfModules.pullback.{u} φ).map m

/-- The actual pullback of a global module frame.
Source: Serre, GAGA, §2; Mathlib SheafOfModules.pullbackObjUnitToUnit. -/
def pullbackModuleFrame {M : SheafOfModules.{u} S} (e : M ≅ SheafOfModules.unit S) :
    (SheafOfModules.pullback.{u} φ).obj M ≅ SheafOfModules.unit R :=
  (SheafOfModules.pullback.{u} φ).mapIso e ≪≫
    asIso (SheafOfModules.pullbackObjUnitToUnit φ)

/-- Computing a pulled-back section in its pulled-back frame is the actual pullback of its scalar endomorphism.
Source: Serre, GAGA, §2, functoriality of module pullback. -/
theorem pullbackSectionHom_frame {M : SheafOfModules.{u} S}
    (m : SheafOfModules.unit S ⟶ M) (e : M ≅ SheafOfModules.unit S) :
    pullbackSectionHom φ m ≫ (pullbackModuleFrame φ e).hom =
      pullbackUnitEndomorphism φ (m ≫ e.hom) := by
  simp only [pullbackSectionHom, pullbackModuleFrame, pullbackUnitEndomorphism,
    Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc]

/-- The scalar coordinate of the actual pulled-back section is its literal ring-map image.
Source: Serre, GAGA, §2; Mathlib SheafOfModules.unitToPushforwardObjUnit_val_app_apply. -/
theorem pullbackSectionHom_coordinate {M : SheafOfModules.{u} S}
    (m : SheafOfModules.unit S ⟶ M) (e : M ≅ SheafOfModules.unit S) (X : C) :
    (pullbackSectionHom φ m ≫ (pullbackModuleFrame φ e).hom).val.app
        (Opposite.op (F.obj X)) (1 : R.obj.obj (Opposite.op (F.obj X))) =
      φ.hom.app (Opposite.op X)
        ((m ≫ e.hom).val.app (Opposite.op X) (1 : S.obj.obj (Opposite.op X))) := by
  rw [pullbackSectionHom_frame]
  exact pullbackUnitEndomorphism_coordinate φ (m ≫ e.hom) X

#print axioms pullbackSectionHom_frame
#print axioms pullbackSectionHom_coordinate
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
