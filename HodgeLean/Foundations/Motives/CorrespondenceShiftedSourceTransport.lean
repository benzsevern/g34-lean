module

public import HodgeLean.Foundations.Motives.CorrespondenceShiftedNormalization

@[expose] public section

/-! # Source changes of mapped shifted morphisms
-/
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- Mapping a shifted morphism preserves ordinary precomposition at its source. -/
theorem shiftedHom_map_precomp
    {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ]
    (G : C ⥤ D) [G.CommShift ℤ] {A₀ A B : C} (n : ℤ)
    (i : A₀ ⟶ A) (β : ShiftedHom A B n) :
    ShiftedHom.map (X := A₀) (Y := B) (a := n) (i ≫ β) G =
      G.map i ≫ β.map G := by
  simp only [ShiftedHom.map, Functor.map_comp, Category.assoc]

end HodgeLean.Foundations.Motives
