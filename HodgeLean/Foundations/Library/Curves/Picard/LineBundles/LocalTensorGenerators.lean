module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.LocalTensorFrames

@[expose] public section

/-! # Local generators of actual tensor module sheaves

The chosen coordinate-one sections generate the tensor on their specified open.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
variable {X : Scheme} {M N : X.Modules}

/-- The tensor of coordinate-one sections has coordinate one in the prescribed tensor frame. -/
theorem tensorLocalFrame_generator (F : FrameCover M) (G : FrameCover N) {U : X.Opens}
    (e : M.restrict U.ι ≅ unit U.toScheme) (f : N.restrict U.ι ≅ unit U.toScheme) :
    localSectionHom (tensor M N) U
        (tensorSection M N U ((frameCoordinate e U le_rfl).symm 1)
          ((frameCoordinate f U le_rfl).symm 1)) ≫ (tensorLocalFrame F G e f).hom =
      𝟙 (unit U.toScheme) := by
  let s := (frameCoordinate e U le_rfl).symm 1
  let t := (frameCoordinate f U le_rfl).symm 1
  let S := tensorSection M N U s t
  apply (SheafOfModules.forget _).map_injective
  apply PresheafOfModules.hom_ext
  intro V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change (tensorLocalFrame F G e f).hom.app V.unop
    ((localSectionHom (tensor M N) U S).app V.unop r) = r
  change (tensorLocalFrame F G e f).hom.app V.unop
    ((show Γ(U.toScheme, V.unop) from r) •
      (show Γ((tensor M N).restrict U.ι, V.unop) from
        (tensor M N).presheaf.map (homOfLE (U.ι_image_le V.unop)).op S)) = r
  rw [Scheme.Modules.Hom.app_smul]
  have he : (tensorLocalFrame F G e f).hom.app V.unop
      ((tensor M N).presheaf.map (homOfLE (U.ι_image_le V.unop)).op S) =
      (1 : Γ(U.toScheme, V.unop)) := by
    dsimp only [S]
    rw [tensorSection_restrict, tensorLocalFrame_section,
      frameCoordinate_restrict e le_rfl (U.ι_image_le V.unop) (U.ι_image_le V.unop),
      frameCoordinate_restrict f le_rfl (U.ι_image_le V.unop) (U.ι_image_le V.unop)]
    dsimp only [s, t]
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    simp only [map_one, one_mul]
  rw [he]
  change (show Γ(U.toScheme, V.unop) from r) * 1 = r
  exact mul_one _

/-- The tensor of coordinate-one sections gives an actual local generator isomorphism. -/
theorem localTensorSectionHom_isIso (F : FrameCover M) (G : FrameCover N) {U : X.Opens}
    (e : M.restrict U.ι ≅ unit U.toScheme) (f : N.restrict U.ι ≅ unit U.toScheme) :
    IsIso (localSectionHom (tensor M N) U
      (tensorSection M N U ((frameCoordinate e U le_rfl).symm 1)
        ((frameCoordinate f U le_rfl).symm 1))) := by
  haveI : IsIso (localSectionHom (tensor M N) U
      (tensorSection M N U ((frameCoordinate e U le_rfl).symm 1)
        ((frameCoordinate f U le_rfl).symm 1)) ≫ (tensorLocalFrame F G e f).hom) := by
    rw [tensorLocalFrame_generator]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (tensorLocalFrame F G e f).hom

end HodgeLean.Foundations.Curves.Picard.LineBundles
