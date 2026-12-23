module

public import HodgeLean.Foundations.Motives.CorrespondenceIntegerModuleFunctor
public import Mathlib.CategoryTheory.Adjunction.Limits

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.Motives

/-- Passing to canonical integer modules preserves colimits. -/
theorem additiveIntegerModuleFunctor_preservesColimits :
    PreservesColimits additiveIntegerModuleFunctor := by
  let e : additiveIntegerModuleFunctor ⋙ (forget₂ (ModuleCat ℤ) AddCommGrpCat) ≅
      𝟭 AddCommGrpCat := NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)
  letI : PreservesColimits
      (additiveIntegerModuleFunctor ⋙ (forget₂ (ModuleCat ℤ) AddCommGrpCat)) :=
    preservesColimits_of_natIso e.symm
  exact preservesColimits_of_reflects_of_preserves additiveIntegerModuleFunctor
    (forget₂ (ModuleCat ℤ) AddCommGrpCat)

end HodgeLean.Foundations.Motives
