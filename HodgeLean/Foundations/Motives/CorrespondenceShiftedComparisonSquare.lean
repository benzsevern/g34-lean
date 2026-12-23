module

public import HodgeLean.Foundations.Motives.CorrespondenceShiftedNormalization

@[expose] public section

/-! # Transport of normalized shifted morphisms across two squares
-/
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- Compatible source and target squares identify the two normalized mapped shifted morphisms. -/
theorem shiftedHom_normalization_square
    {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ]
    (G : C ⥤ D) [G.CommShift ℤ] {A₀ A B B₀ : C} {A₁ L₀ L₁ B₁ : D} (n : ℤ)
    (β : ShiftedHom A B n) (i₀ : A₀ ⟶ A) (j₀ : B ⟶ B₀)
    (i₁ : A₁ ⟶ L₀) (s : L₀ ⟶ G.obj A) (t : G.obj B ⟶ L₁) (j₁ : L₁ ⟶ B₁)
    (s' : A₁ ⟶ G.obj A₀) (t' : G.obj B₀ ⟶ B₁)
    (hs : i₁ ≫ s = s' ≫ G.map i₀) (ht : t ≫ j₁ = G.map j₀ ≫ t') :
    i₁ ≫ s ≫ β.map G ≫ t⟦n⟧' ≫ j₁⟦n⟧' =
      s' ≫ ShiftedHom.map (X := A₀) (Y := B₀) (a := n) (i₀ ≫ β ≫ j₀⟦n⟧') G ≫ t'⟦n⟧' := by
  rw [shiftedHom_map_normalization]
  simp only [Category.assoc]
  rw [← Functor.map_comp, ht, Functor.map_comp]
  simpa only [Category.assoc] using congrArg
    (fun v => v ≫ β.map G ≫ (G.map j₀)⟦n⟧' ≫ t'⟦n⟧') hs

end HodgeLean.Foundations.Motives
