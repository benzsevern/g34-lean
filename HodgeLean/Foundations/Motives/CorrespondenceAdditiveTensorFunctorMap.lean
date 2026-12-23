module

public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveTensorFunctor

@[expose] public section

/-! # Naturality of tensoring in the first presheaf factor
-/
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- A map of first factors gives a natural map between the actual tensor functors. -/
def additiveTensorPresheafFunctorMap {C : Type} [Category C]
    {F F' : Cᵒᵖ ⥤ AddCommGrpCat} (f : F ⟶ F') :
    additiveTensorPresheafFunctor F ⟶ additiveTensorPresheafFunctor F' where
  app G := additiveTensorPresheafMap f (𝟙 G)
  naturality {G G'} g := by
    change additiveTensorPresheafMap (𝟙 F) g ≫ additiveTensorPresheafMap f (𝟙 G') =
      additiveTensorPresheafMap f (𝟙 G) ≫ additiveTensorPresheafMap (𝟙 F') g
    rw [additiveTensorPresheafMap_comp, additiveTensorPresheafMap_comp]
    simp only [Category.id_comp, Category.comp_id]

end HodgeLean.Foundations.Motives
