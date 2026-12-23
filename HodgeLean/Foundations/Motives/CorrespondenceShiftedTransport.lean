module

public import HodgeLean.Foundations.Motives.CorrespondenceHypercohomologyPullback

@[expose] public section

/-! # Shifted morphism transport across commuting squares
-/

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- A shift-compatible functor carries a commuting square to the shifted composite square. -/
theorem shiftedHom_map_square
    {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ]
    (G : C ⥤ D) [G.CommShift ℤ] {A B₀ B₁ : C} {L₀ L₁ : D} (n : ℤ)
    (β : ShiftedHom A B₀ n) (v : B₀ ⟶ B₁)
    (t₀ : G.obj B₀ ⟶ L₀) (t₁ : G.obj B₁ ⟶ L₁) (w : L₀ ⟶ L₁)
    (h : G.map v ≫ t₁ = t₀ ≫ w) :
    ShiftedHom.map (X := A) (Y := B₁) (a := n) (β ≫ v⟦n⟧') G ≫ t₁⟦n⟧' =
      β.map G ≫ t₀⟦n⟧' ≫ w⟦n⟧' := by
  simp only [ShiftedHom.map, Functor.map_comp, Category.assoc]
  rw [Functor.commShiftIso_hom_naturality_assoc]
  rw [← Functor.map_comp, h, Functor.map_comp]

end HodgeLean.Foundations.Motives
