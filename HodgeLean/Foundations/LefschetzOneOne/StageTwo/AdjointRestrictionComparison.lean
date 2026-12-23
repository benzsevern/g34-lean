module

public import Mathlib.CategoryTheory.Adjunction.CompositionIso

@[expose] public section

/-! The actual hom-set characterization of the canonical comparison between composite left adjoints. -/
noncomputable section
set_option maxHeartbeats 200000
open CategoryTheory
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo
universe v₀ v₁ v₂ u₀ u₁ u₂
variable {C₀ : Type u₀} [Category.{v₀} C₀]
variable {C₁ : Type u₁} [Category.{v₁} C₁]
variable {C₂ : Type u₂} [Category.{v₂} C₂]
variable {F₀₁ : C₀ ⥤ C₁} {F₁₂ : C₁ ⥤ C₂} {F₀₂ : C₀ ⥤ C₂}
variable {G₁₀ : C₁ ⥤ C₀} {G₂₁ : C₂ ⥤ C₁} {G₂₀ : C₂ ⥤ C₀}

/-- The canonical comparison of composite left adjoints carries a morphism to its exact right-adjoint comparison.
Source: Mathlib CategoryTheory.unit_conjugateEquiv_symm and Adjunction.leftAdjointCompIso. -/
theorem leftAdjointCompIso_homEquiv
    (a₀₁ : F₀₁ ⊣ G₁₀) (a₁₂ : F₁₂ ⊣ G₂₁) (a₀₂ : F₀₂ ⊣ G₂₀)
    (e : G₂₁ ⋙ G₁₀ ≅ G₂₀) (X : C₀) (Y : C₂) (m : F₀₂.obj X ⟶ Y) :
    (a₀₁.comp a₁₂).homEquiv X Y
        (((Adjunction.leftAdjointCompIso a₀₁ a₁₂ a₀₂ e).hom.app X) ≫ m) =
      (a₀₂.homEquiv X Y m) ≫ e.inv.app Y := by
  have hu := unit_conjugateEquiv_symm a₀₂ (a₀₁.comp a₁₂) e.inv X
  change a₀₂.unit.app X ≫ e.inv.app (F₀₂.obj X) =
    (a₀₁.comp a₁₂).unit.app X ≫
      (G₂₁ ⋙ G₁₀).map ((Adjunction.leftAdjointCompIso a₀₁ a₁₂ a₀₂ e).hom.app X) at hu
  change (a₀₁.comp a₁₂).unit.app X ≫ (G₂₁ ⋙ G₁₀).map
    ((Adjunction.leftAdjointCompIso a₀₁ a₁₂ a₀₂ e).hom.app X ≫ m) =
    (a₀₂.unit.app X ≫ G₂₀.map m) ≫ e.inv.app Y
  rw [Functor.map_comp, ← Category.assoc, ← hu, Category.assoc,
    ← e.inv.naturality m, ← Category.assoc]

#print axioms leftAdjointCompIso_homEquiv
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
