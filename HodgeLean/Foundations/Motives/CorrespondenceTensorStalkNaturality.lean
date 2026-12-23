module

public import HodgeLean.Foundations.Motives.CorrespondenceTensorStalkEvaluation
public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveTensorMap

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped TensorProduct
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The actual tensor-stalk comparison is natural in both presheaves. -/
theorem additiveTensorPresheafStalkIso_naturality (Y : TopCat.{0})
    {F G F' G' : TopCat.Presheaf AddCommGrpCat.{0} Y}
    (f : F ⟶ F') (g : G ⟶ G') (x : Y) :
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map (additiveTensorPresheafMap f g) ≫
      (additiveTensorPresheafStalkIso Y F' G' x).hom =
    (additiveTensorPresheafStalkIso Y F G x).hom ≫
      (additiveGroupTensorBifunctor.map
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map f)).app (G.stalk x) ≫
      (additiveGroupTensorBifunctor.obj (F'.stalk x)).map
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map g) := by
  apply TopCat.Presheaf.stalk_hom_ext (additiveTensorPresheaf F G)
  intro U hx
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.toIntLinearMap_injective
  apply TensorProduct.ext'
  intro a b
  change (additiveTensorPresheafStalkIso Y F' G' x).hom
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map
        (additiveTensorPresheafMap f g)
        (TopCat.Presheaf.germ (additiveTensorPresheaf F G) U x hx (a ⊗ₜ[ℤ] b))) = _
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
  change (additiveTensorPresheafStalkIso Y F' G' x).hom
      (TopCat.Presheaf.germ (additiveTensorPresheaf F' G') U x hx
        (f.app (op U) a ⊗ₜ[ℤ] g.app (op U) b)) = _
  rw [additiveTensorPresheafStalkIso_tmul]
  change _ = ((additiveGroupTensorBifunctor.map _).app _ ≫
    (additiveGroupTensorBifunctor.obj _).map _)
      ((additiveTensorPresheafStalkIso Y F G x).hom
        (TopCat.Presheaf.germ (additiveTensorPresheaf F G) U x hx (a ⊗ₜ[ℤ] b)))
  rw [additiveTensorPresheafStalkIso_tmul]
  change _ = ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map f) (F.germ U x hx a) ⊗ₜ[ℤ]
    ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map g) (G.germ U x hx b)
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply,
    TopCat.Presheaf.stalkFunctor_map_germ_apply]

end HodgeLean.Foundations.Motives
