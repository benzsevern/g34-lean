module

public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveTensorPresheaf

@[expose] public section

/-! # Maps on additive tensor presheaves
-/
noncomputable section
open CategoryTheory
open scoped TensorProduct
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- Two presheaf morphisms act on their sectionwise integer tensor product. -/
def additiveTensorPresheafMap {C : Type} [Category C]
    {F G F' G' : Cᵒᵖ ⥤ AddCommGrpCat} (f : F ⟶ F') (g : G ⟶ G') :
    additiveTensorPresheaf F G ⟶ additiveTensorPresheaf F' G' where
  app U := AddCommGrpCat.ofHom
    (TensorProduct.map (f.app U).hom.toIntLinearMap
      (g.app U).hom.toIntLinearMap).toAddMonoidHom
  naturality {U V} i := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.toIntLinearMap_injective
    apply TensorProduct.ext'
    intro a b
    change TensorProduct.map _ _ (TensorProduct.map _ _ (a ⊗ₜ[ℤ] b)) =
      TensorProduct.map _ _ (TensorProduct.map _ _ (a ⊗ₜ[ℤ] b))
    simp only [TensorProduct.map_tmul, AddMonoidHom.coe_toIntLinearMap]
    congr 1
    · exact ConcreteCategory.congr_hom (f.naturality i) a
    · exact ConcreteCategory.congr_hom (g.naturality i) b

end HodgeLean.Foundations.Motives
