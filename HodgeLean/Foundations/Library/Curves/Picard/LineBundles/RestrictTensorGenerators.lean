module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.RestrictTensorSections
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.LocalTensorGenerators
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.LocalFrameGenerators
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.TensorUnitSections

@[expose] public section

/-! # Restriction tensor comparisons on local generators

The actual comparison respects the local section morphisms and their coordinate-one generators.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
variable {X : Scheme} {M N : X.Modules}

/-- Open tensor comparison intertwines the actual morphisms from local sections. -/
theorem restrictTensorHom_localSection (U : X.Opens) (s : Γ(M, U)) (t : Γ(N, U)) :
    localSectionHom (tensor M N) U (tensorSection M N U s t) ≫ restrictTensorHom U.ι M N =
      (tensorUnit (unit U.toScheme)).inv ≫
        tensorMap (localSectionHom M U s) (localSectionHom N U t) := by
  let S := tensorSection M N U s t
  apply (SheafOfModules.forget _).map_injective
  apply PresheafOfModules.hom_ext
  intro V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change (restrictTensorHom U.ι M N).app V.unop
    ((localSectionHom (tensor M N) U S).app V.unop r) =
    (tensorMap (localSectionHom M U s) (localSectionHom N U t)).app V.unop
      ((tensorUnit (unit U.toScheme)).inv.app V.unop r)
  rw [tensorUnit_inv_section, tensorMap_section]
  change (restrictTensorHom U.ι M N).app V.unop
    ((show Γ(U.toScheme, V.unop) from r) •
      (show Γ((tensor M N).restrict U.ι, V.unop) from
        (tensor M N).presheaf.map (homOfLE (U.ι_image_le V.unop)).op S)) =
    tensorSection (M.restrict U.ι) (N.restrict U.ι) V.unop
      ((1 : Γ(U.toScheme, V.unop)) • (show Γ(M.restrict U.ι, V.unop) from
        M.presheaf.map (homOfLE (U.ι_image_le V.unop)).op s))
      ((show Γ(U.toScheme, V.unop) from r) • (show Γ(N.restrict U.ι, V.unop) from
        N.presheaf.map (homOfLE (U.ι_image_le V.unop)).op t))
  rw [Scheme.Modules.Hom.app_smul]
  have he : (restrictTensorHom U.ι M N).app V.unop
      ((tensor M N).presheaf.map (homOfLE (U.ι_image_le V.unop)).op S) =
      tensorSection (M.restrict U.ι) (N.restrict U.ι) V.unop
        (M.presheaf.map (homOfLE (U.ι_image_le V.unop)).op s)
        (N.presheaf.map (homOfLE (U.ι_image_le V.unop)).op t) := by
    exact (congrArg ((restrictTensorHom U.ι M N).app V.unop)
      (tensorSection_restrict M N (U.ι_image_le V.unop) s t)).trans
        (restrictTensorHom_section U.ι M N V.unop _ _)
  rw [he, one_smul, tensorSection_smul_right]

/-- Restriction tensor comparison is invertible on an open with two prescribed frames. -/
theorem restrictTensorHom_isIso_on_frame (F : FrameCover M) (G : FrameCover N) {U : X.Opens}
    (e : M.restrict U.ι ≅ unit U.toScheme) (f : N.restrict U.ι ≅ unit U.toScheme) :
    IsIso (restrictTensorHom U.ι M N) := by
  let s := (frameCoordinate e U le_rfl).symm 1
  let t := (frameCoordinate f U le_rfl).symm 1
  haveI : IsIso (localSectionHom M U s) := localSectionHom_isIso_of_frame F e
  haveI : IsIso (localSectionHom N U t) := localSectionHom_isIso_of_frame G f
  haveI : IsIso (localSectionHom (tensor M N) U (tensorSection M N U s t)) :=
    localTensorSectionHom_isIso F G e f
  haveI : IsIso (tensorMap (localSectionHom M U s) (localSectionHom N U t)) := tensorMap_isIso _ _
  haveI : IsIso (localSectionHom (tensor M N) U (tensorSection M N U s t) ≫
      restrictTensorHom U.ι M N) := by
    rw [restrictTensorHom_localSection]
    infer_instance
  exact IsIso.of_isIso_comp_left (localSectionHom (tensor M N) U (tensorSection M N U s t)) _

end HodgeLean.Foundations.Curves.Picard.LineBundles
