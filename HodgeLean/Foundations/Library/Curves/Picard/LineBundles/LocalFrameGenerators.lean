module

public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.TensorFrameSections
public import HodgeLean.Foundations.Library.Curves.Picard.LineBundles.SectionMaps

@[expose] public section

/-! # Coordinate-one sections as actual local module generators

The matching reconstruction retains the specified geometric frame.
-/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
variable {X : Scheme} {M : X.Modules}

/-- A matching reconstruction frame retaining one prescribed geometric frame. -/
def coverLocalFrame (F : FrameCover M) {U : X.Opens}
    (e : M.restrict U.ι ≅ unit U.toScheme) : M.restrict U.ι ≅ unit U.toScheme :=
  (Scheme.Modules.restrictFunctor U.ι).mapIso (F.withFrame e).matchingIso ≪≫
    Matching.frameOn (F.withFrame e).cocycle none U le_rfl

/-- The reconstructed local frame reads the prescribed section coordinate. -/
theorem coverLocalFrame_section (F : FrameCover M) {U : X.Opens}
    (e : M.restrict U.ι ≅ unit U.toScheme) (V : U.toScheme.Opens) (s : Γ(M, U.ι ''ᵁ V)) :
    (coverLocalFrame F e).hom.app V s =
      (U.ι.appIso V).hom (frameCoordinate e (U.ι ''ᵁ V) (U.ι_image_le V) s) := by
  change (Matching.frameOn (F.withFrame e).cocycle none U le_rfl).hom.app V
    ((F.withFrame e).matchingIso.hom.app (U.ι ''ᵁ V) s) = _
  rw [Matching.frameOn_app, FrameCover.matchingIso_hom_app,
    FrameCover.coordinate_toMatching (F.withFrame e)]
  rfl

/-- A prescribed coordinate-one section is read as one by the reconstructed local frame. -/
theorem coverLocalFrame_generator (F : FrameCover M) {U : X.Opens}
    (e : M.restrict U.ι ≅ unit U.toScheme) :
    localSectionHom M U ((frameCoordinate e U le_rfl).symm 1) ≫ (coverLocalFrame F e).hom =
      𝟙 (unit U.toScheme) := by
  let s := (frameCoordinate e U le_rfl).symm 1
  apply (SheafOfModules.forget _).map_injective
  apply PresheafOfModules.hom_ext
  intro V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change (coverLocalFrame F e).hom.app V.unop ((localSectionHom M U s).app V.unop r) = r
  change (coverLocalFrame F e).hom.app V.unop
    ((show Γ(U.toScheme, V.unop) from r) •
      (show Γ(M.restrict U.ι, V.unop) from M.presheaf.map (homOfLE (U.ι_image_le V.unop)).op s)) = r
  rw [Scheme.Modules.Hom.app_smul]
  have he : (coverLocalFrame F e).hom.app V.unop
      (M.presheaf.map (homOfLE (U.ι_image_le V.unop)).op s) =
      (1 : Γ(U.toScheme, V.unop)) := by
    rw [coverLocalFrame_section,
      frameCoordinate_restrict e le_rfl (U.ι_image_le V.unop) (U.ι_image_le V.unop)]
    dsimp only [s]
    rw [LinearEquiv.apply_symm_apply]
    simp only [map_one]
  rw [he]
  change (show Γ(U.toScheme, V.unop) from r) * 1 = r
  exact mul_one _

/-- The coordinate-one section defines an actual local generator isomorphism. -/
theorem localSectionHom_isIso_of_frame (F : FrameCover M) {U : X.Opens}
    (e : M.restrict U.ι ≅ unit U.toScheme) :
    IsIso (localSectionHom M U ((frameCoordinate e U le_rfl).symm 1)) := by
  haveI : IsIso (localSectionHom M U ((frameCoordinate e U le_rfl).symm 1) ≫
      (coverLocalFrame F e).hom) := by
    rw [coverLocalFrame_generator]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (coverLocalFrame F e).hom

end HodgeLean.Foundations.Curves.Picard.LineBundles
