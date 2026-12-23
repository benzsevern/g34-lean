module

public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveGroupTensorAdditive

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives

/-- The integer tensor bifunctor is additive in its second argument. -/
instance additiveGroupTensorBifunctor_obj_additive (A : AddCommGrpCat.{0}) :
    (additiveGroupTensorBifunctor.obj A).Additive := by
  change (additiveIntegerModuleFunctor ⋙
    MonoidalCategory.tensorLeft (ModuleCat.of ℤ A) ⋙
      (forget₂ (ModuleCat ℤ) AddCommGrpCat)).Additive
  infer_instance

end HodgeLean.Foundations.Motives
