module

public import HodgeLean.Foundations.Program.G34Native.PeripheralBasedStemAction

@[expose] public section

/-! # Cancellation of a retained stem after a based loop prefix -/
set_option maxHeartbeats 400000
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Program.G34Native

/-- A homotopy with a loop prefix identifies the exact stem difference. -/
theorem peripheral_stem_prefix_difference {X : Type} [TopologicalSpace X]
    {o z : X} (k q : Path o z) (u : Path o o)
    (h : q.Homotopic (u.trans k)) :
    FundamentalGroup.fromPath ⟦q.trans k.symm⟧ = FundamentalGroup.fromPath ⟦u⟧ := by
  have hq : (⟦q.trans k.symm⟧ : Path.Homotopic.Quotient o o) =
      ⟦(u.trans k).trans k.symm⟧ :=
    Quotient.sound (h.hcomp (Path.Homotopic.refl k.symm))
  rw [hq]
  let K : FundamentalGroupoid.mk o ⟶ FundamentalGroupoid.mk z := ⟦k⟧
  let U : FundamentalGroupoid.mk o ⟶ FundamentalGroupoid.mk o := ⟦u⟧
  apply End.ext
  change (U ≫ K) ≫ Groupoid.inv K = U
  simp only [Category.assoc, Groupoid.comp_inv, Category.comp_id]

/-- Concatenation of two based loop prefixes reverses their group product. -/
theorem peripheral_loop_prefix_product {X : Type} [TopologicalSpace X]
    {o : X} (u v : Path o o) :
    FundamentalGroup.fromPath ⟦u.trans v⟧ =
      FundamentalGroup.fromPath ⟦v⟧ * FundamentalGroup.fromPath ⟦u⟧ := by
  rfl

/-- The loop prefix acts by inverse conjugation on a retained peripheral circle. -/
theorem peripheral_stem_prefix_action {X : Type} [TopologicalSpace X]
    {o z : X} (k q : Path o z) (u : Path o o) (c : Path z z)
    (h : q.Homotopic (u.trans k)) :
    FundamentalGroup.fromPath ⟦q.trans (c.trans q.symm)⟧ =
      (FundamentalGroup.fromPath ⟦u⟧)⁻¹ *
        FundamentalGroup.fromPath ⟦k.trans (c.trans k.symm)⟧ *
        FundamentalGroup.fromPath ⟦u⟧ := by
  rw [peripheral_stem_difference_action k q c, peripheral_stem_prefix_difference k q u h]

#print axioms peripheral_stem_prefix_action
#print axioms peripheral_stem_prefix_difference
#print axioms peripheral_loop_prefix_product
end HodgeLean.Foundations.Program.G34Native
