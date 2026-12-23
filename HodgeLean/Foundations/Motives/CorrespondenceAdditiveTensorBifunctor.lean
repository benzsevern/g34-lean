module

public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveTensorFunctorMap

@[expose] public section

/-! # The bifunctor of actual additive presheaf tensor products
-/
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- The actual sectionwise integer tensor product is functorial in both arguments. -/
def additiveTensorPresheafBifunctor (C : Type) [Category C] :
    (Cᵒᵖ ⥤ AddCommGrpCat) ⥤
      (Cᵒᵖ ⥤ AddCommGrpCat) ⥤ (Cᵒᵖ ⥤ AddCommGrpCat) where
  obj F := additiveTensorPresheafFunctor F
  map f := additiveTensorPresheafFunctorMap f
  map_id F := by
    apply NatTrans.ext
    funext G
    exact additiveTensorPresheafMap_id F G
  map_comp f g := by
    apply NatTrans.ext
    funext G
    change additiveTensorPresheafMap (f ≫ g) (𝟙 G) =
      additiveTensorPresheafMap f (𝟙 G) ≫ additiveTensorPresheafMap g (𝟙 G)
    simpa only [Category.id_comp] using
      (additiveTensorPresheafMap_comp f (𝟙 G) g (𝟙 G)).symm

end HodgeLean.Foundations.Motives
