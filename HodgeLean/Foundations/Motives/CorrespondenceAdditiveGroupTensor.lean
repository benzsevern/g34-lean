module

public import HodgeLean.Foundations.Motives.CorrespondenceIntegerModuleFunctor
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace HodgeLean.Foundations.Motives

/-- The integer tensor bifunctor on abelian groups, transported from integer modules. -/
def additiveGroupTensorBifunctor : AddCommGrpCat.{0} ⥤ AddCommGrpCat.{0} ⥤ AddCommGrpCat.{0} :=
  additiveIntegerModuleFunctor ⋙ curriedTensor (C := ModuleCat ℤ) ⋙
    (Functor.whiskeringRight (ModuleCat ℤ) (ModuleCat ℤ) AddCommGrpCat).obj
      (forget₂ (ModuleCat ℤ) AddCommGrpCat) ⋙
    (Functor.whiskeringLeft AddCommGrpCat (ModuleCat ℤ) AddCommGrpCat).obj
      additiveIntegerModuleFunctor

end HodgeLean.Foundations.Motives
