module

public import Mathlib.CategoryTheory.Adjunction.Basic

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo
universe v₀ v₁ v₂ u₀ u₁ u₂
variable {C₀ : Type u₀} [Category.{v₀} C₀]
variable {C₁ : Type u₁} [Category.{v₁} C₁]
variable {C₂ : Type u₂} [Category.{v₂} C₂]
variable {F₀₁ : C₀ ⥤ C₁} {F₁₂ : C₁ ⥤ C₂}
variable {G₁₀ : C₁ ⥤ C₀} {G₂₁ : C₂ ⥤ C₁}

/-- A mapped morphism followed by a local morphism has the composite of their adjuncts as its mate.
Source: Mathlib Adjunction.comp_homEquiv and homEquiv_naturality_left. -/
theorem comp_homEquiv_map_comp (a : F₀₁ ⊣ G₁₀) (b : F₁₂ ⊣ G₂₁)
    {X : C₀} {Y : C₁} {Z : C₂} (g : F₀₁.obj X ⟶ Y) (m : F₁₂.obj Y ⟶ Z) :
    (a.comp b).homEquiv X Z (F₁₂.map g ≫ m) =
      a.homEquiv X Y g ≫ G₁₀.map (b.homEquiv Y Z m) := by
  simp only [Adjunction.comp_homEquiv, Equiv.trans_apply]
  rw [b.homEquiv_naturality_left, a.homEquiv_naturality_right]

#print axioms comp_homEquiv_map_comp
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
