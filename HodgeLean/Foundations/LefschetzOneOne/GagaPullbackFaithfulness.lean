module

public import HodgeLean.Foundations.LefschetzOneOne.GagaRegularEvaluation
public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.PullbackUnitCoordinates

@[expose] public section

/-! # Detection of scalar morphisms by module pullback -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.LefschetzOneOne

section RingedSites
universe v₁ v₂ u₁ u₂ u
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
variable {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
variable [Functor.IsContinuous F J K]
variable (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)
variable [(SheafOfModules.pushforward.{u} φ).IsRightAdjoint] [F.Final]

/-- Sectionwise injective ring maps detect scalar endomorphisms after pullback. -/
theorem pullback_unit_map_injective
    (hφ : ∀ Y : C, Function.Injective (φ.hom.app (Opposite.op Y))) :
    Function.Injective (fun f : SheafOfModules.unit S ⟶ SheafOfModules.unit S ↦
      (SheafOfModules.pullback.{u} φ).map f) := by
  intro f g hfg
  change (SheafOfModules.pullback.{u} φ).map f =
    (SheafOfModules.pullback.{u} φ).map g at hfg
  have he : StageTwo.pullbackUnitEndomorphism φ f =
      StageTwo.pullbackUnitEndomorphism φ g := by
    simp only [StageTwo.pullbackUnitEndomorphism, hfg]
  apply (SheafOfModules.unit S).unitHomEquiv.injective
  apply Subtype.ext
  funext Y
  change f.val.app Y (1 : S.obj.obj Y) = g.val.app Y (1 : S.obj.obj Y)
  apply hφ Y.unop
  rw [← StageTwo.pullbackUnitEndomorphism_coordinate,
    ← StageTwo.pullbackUnitEndomorphism_coordinate, he]

/-- The same detection holds between modules with specified rank-one frames. -/
theorem pullback_map_injective_of_frames
    (hφ : ∀ Y : C, Function.Injective (φ.hom.app (Opposite.op Y)))
    {M N : SheafOfModules.{u} S}
    (eM : M ≅ SheafOfModules.unit S) (eN : N ≅ SheafOfModules.unit S) :
    Function.Injective (fun f : M ⟶ N ↦ (SheafOfModules.pullback.{u} φ).map f) := by
  intro f g hfg
  change (SheafOfModules.pullback.{u} φ).map f =
    (SheafOfModules.pullback.{u} φ).map g at hfg
  apply (cancel_epi eM.inv).1
  apply (cancel_mono eN.hom).1
  apply pullback_unit_map_injective φ hφ
  simp only [Functor.map_comp, hfg]

end RingedSites
#print axioms pullback_unit_map_injective
#print axioms pullback_map_injective_of_frames
end HodgeLean.Foundations.LefschetzOneOne
