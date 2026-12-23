module

public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.CategoryTheory.Limits.Preserves.Basic

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.Motives

/-- An abelian group with its canonical integer module structure. -/
def additiveIntegerModuleFunctor : AddCommGrpCat.{0} ⥤ ModuleCat.{0} ℤ where
  obj A := ModuleCat.of ℤ A
  map f := ModuleCat.ofHom f.hom.toIntLinearMap
  map_id _ := rfl
  map_comp _ _ := rfl

end HodgeLean.Foundations.Motives
