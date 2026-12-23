module

public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveTensorMapIdentity

@[expose] public section

/-! # Composition on additive tensor presheaves
-/
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- The sectionwise tensor product respects composition in both factors. -/
theorem additiveTensorPresheafMap_comp {C : Type} [Category C]
    {F₁ F₂ F₃ G₁ G₂ G₃ : Cᵒᵖ ⥤ AddCommGrpCat}
    (f : F₁ ⟶ F₂) (g : G₁ ⟶ G₂) (f' : F₂ ⟶ F₃) (g' : G₂ ⟶ G₃) :
    additiveTensorPresheafMap f g ≫ additiveTensorPresheafMap f' g' =
      additiveTensorPresheafMap (f ≫ f') (g ≫ g') := by
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.toIntLinearMap_injective
  apply TensorProduct.ext'
  intro a b
  rfl

end HodgeLean.Foundations.Motives
