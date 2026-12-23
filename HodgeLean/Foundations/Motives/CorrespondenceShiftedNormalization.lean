module

public import HodgeLean.Foundations.Motives.CorrespondenceShiftedTransport

@[expose] public section

/-! # Change of source and target for a mapped shifted morphism
-/
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- Mapping a shifted morphism preserves ordinary changes of its source and target. -/
theorem shiftedHom_map_normalization
    {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ]
    (G : C ⥤ D) [G.CommShift ℤ] {A₀ A₁ B₀ B₁ : C} (n : ℤ)
    (i : A₁ ⟶ A₀) (β : ShiftedHom A₀ B₀ n) (j : B₀ ⟶ B₁) :
    ShiftedHom.map (X := A₁) (Y := B₁) (a := n) (i ≫ β ≫ j⟦n⟧') G =
      G.map i ≫ β.map G ≫ (G.map j)⟦n⟧' := by
  simp only [ShiftedHom.map, Functor.map_comp, Category.assoc]
  rw [Functor.commShiftIso_hom_naturality]

end HodgeLean.Foundations.Motives
