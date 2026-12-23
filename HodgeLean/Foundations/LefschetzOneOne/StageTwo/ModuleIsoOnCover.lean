module

public import Mathlib.CategoryTheory.Sites.LocalProperties
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo
universe v u w
variable {C : Type w} [Category C] {J : GrothendieckTopology C}
variable (R : Sheaf J RingCat.{u})

/-- A module morphism which is invertible on a covering family is invertible globally.
Source: Mathlib Sheaf.isIso_of_coversTop. -/
theorem module_isIso_of_coversTop {ι : Type*} (U : ι → C) (hU : J.CoversTop U)
    {M N : SheafOfModules.{v} R} (g : M ⟶ N)
    (h : ∀ i, IsIso ((SheafOfModules.overFunctor R (U i)).map g)) : IsIso g := by
  haveI : IsIso ((SheafOfModules.toSheaf R).map g) := by
    apply Sheaf.isIso_of_coversTop hU
    intro i
    haveI := h i
    change IsIso ((SheafOfModules.toSheaf (R.over (U i))).map
      ((SheafOfModules.overFunctor R (U i)).map g))
    infer_instance
  exact isIso_of_reflects_iso g (SheafOfModules.toSheaf R)

#print axioms module_isIso_of_coversTop
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
