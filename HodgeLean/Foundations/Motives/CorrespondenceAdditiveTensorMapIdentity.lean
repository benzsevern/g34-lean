module

public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveTensorMap

@[expose] public section

/-! # Identity maps of additive tensor presheaves
-/
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- The sectionwise tensor product sends two identity maps to the identity. -/
theorem additiveTensorPresheafMap_id {C : Type} [Category C]
    (F G : Cᵒᵖ ⥤ AddCommGrpCat) :
    additiveTensorPresheafMap (𝟙 F) (𝟙 G) = 𝟙 (additiveTensorPresheaf F G) := by
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.toIntLinearMap_injective
  apply TensorProduct.ext'
  intro a b
  rfl

end HodgeLean.Foundations.Motives
