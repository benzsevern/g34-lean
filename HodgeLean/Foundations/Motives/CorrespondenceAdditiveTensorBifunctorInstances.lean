module

public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveTensorBifunctorAdditive

@[expose] public section

/-! # Additive instances for the actual tensor bifunctor
-/
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- Each value of the actual tensor bifunctor is an additive functor. -/
instance additiveTensorPresheafBifunctor_obj_additive (C : Type) [Category C]
    (F : Cᵒᵖ ⥤ AddCommGrpCat) : ((additiveTensorPresheafBifunctor C).obj F).Additive :=
  additiveTensorPresheafFunctor_additive F

end HodgeLean.Foundations.Motives
