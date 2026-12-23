module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.OpenTensorInvertibility
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.PullbackFrames
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.PullbackTensorCoherence

@[expose] public section

/-! # Local invertibility of actual line tensor pullback

The comparison follows the open restriction square in both orders.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

/-- The actual line tensor pullback comparison is invertible over an inverse-image frame open. -/
theorem pullbackTensorHom_restrict_isIso {X Y : Scheme} (f : X ⟶ Y) (L M : Line Y)
    (U : Y.Opens) (eL : L.module.restrict U.ι ≅ unit U.toScheme)
    (eM : M.module.restrict U.ι ≅ unit U.toScheme) :
    IsIso ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).map
      (pullbackTensorHom f L.module M.module)) := by
  let r := f ∣_ U
  let s := (f ⁻¹ᵁ U).ι
  haveI : IsIso (pullbackTensorHom U.ι L.module M.module) :=
    pullbackTensorHom_isIso_openOnFrame L.frameCover M.frameCover eL eM
  haveI : IsIso (pullbackTensorHom r
      ((Scheme.Modules.pullback U.ι).obj L.module) ((Scheme.Modules.pullback U.ι).obj M.module)) :=
    pullbackTensorHom_isIso_of_unitIso r
      (((Scheme.Modules.restrictFunctorIsoPullback U.ι).app L.module).symm ≪≫ eL)
      (((Scheme.Modules.restrictFunctorIsoPullback U.ι).app M.module).symm ≪≫ eM)
  haveI : IsIso (tensorMap ((Scheme.Modules.pullbackComp r U.ι).app L.module).inv
      ((Scheme.Modules.pullbackComp r U.ι).app M.module).inv) := tensorMap_isIso _ _
  haveI : IsIso (pullbackTensorHom (r ≫ U.ι) L.module M.module ≫
      tensorMap ((Scheme.Modules.pullbackComp r U.ι).app L.module).inv
        ((Scheme.Modules.pullbackComp r U.ι).app M.module).inv) := by
    rw [pullbackTensorHom_composition]
    infer_instance
  haveI : IsIso (pullbackTensorHom (r ≫ U.ι) L.module M.module) :=
    IsIso.of_isIso_comp_right _
      (tensorMap ((Scheme.Modules.pullbackComp r U.ι).app L.module).inv
        ((Scheme.Modules.pullbackComp r U.ι).app M.module).inv)
  haveI : IsIso (pullbackTensorHom (s ≫ f) L.module M.module) := by
    rw [← morphismRestrict_ι f U]
    infer_instance
  haveI : IsIso (pullbackTensorHom s
      ((Scheme.Modules.pullback f).obj L.module) ((Scheme.Modules.pullback f).obj M.module)) :=
    pullbackTensorHom_isIso_openOnFrame (L.pullback f).frameCover (M.pullback f).frameCover
      (pullbackFrame f L.module U eL) (pullbackFrame f M.module U eM)
  haveI : IsIso (tensorMap ((Scheme.Modules.pullbackComp s f).app L.module).inv
      ((Scheme.Modules.pullbackComp s f).app M.module).inv) := tensorMap_isIso _ _
  haveI : IsIso (((Scheme.Modules.pullbackComp s f).app (tensor L.module M.module)).inv ≫
      (Scheme.Modules.pullback s).map (pullbackTensorHom f L.module M.module) ≫
      pullbackTensorHom s ((Scheme.Modules.pullback f).obj L.module)
        ((Scheme.Modules.pullback f).obj M.module)) := by
    rw [← pullbackTensorHom_composition]
    infer_instance
  haveI : IsIso ((Scheme.Modules.pullback s).map (pullbackTensorHom f L.module M.module) ≫
      pullbackTensorHom s ((Scheme.Modules.pullback f).obj L.module)
        ((Scheme.Modules.pullback f).obj M.module)) :=
    IsIso.of_isIso_comp_left ((Scheme.Modules.pullbackComp s f).app
      (tensor L.module M.module)).inv _
  haveI : IsIso ((Scheme.Modules.pullback s).map (pullbackTensorHom f L.module M.module)) :=
    IsIso.of_isIso_comp_right _ (pullbackTensorHom s ((Scheme.Modules.pullback f).obj L.module)
      ((Scheme.Modules.pullback f).obj M.module))
  exact (NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorIsoPullback s)
    (pullbackTensorHom f L.module M.module)).mpr inferInstance

end HodgeLean.Foundations.Curves.Picard.LineBundles
