module

public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveTensorMapComposition

@[expose] public section

/-! # Tensoring an additive presheaf with a fixed first factor
-/
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- Sectionwise tensoring with a fixed additive presheaf is functorial. -/
def additiveTensorPresheafFunctor {C : Type} [Category C]
    (F : Cᵒᵖ ⥤ AddCommGrpCat) :
    (Cᵒᵖ ⥤ AddCommGrpCat) ⥤ (Cᵒᵖ ⥤ AddCommGrpCat) where
  obj G := additiveTensorPresheaf F G
  map g := additiveTensorPresheafMap (𝟙 F) g
  map_id G := additiveTensorPresheafMap_id F G
  map_comp g h := by
    simpa only [Category.id_comp] using
      (additiveTensorPresheafMap_comp (𝟙 F) g (𝟙 F) h).symm

end HodgeLean.Foundations.Motives
