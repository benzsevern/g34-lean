module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

@[expose] public section

/-! # Conjugacy of based loops from a free homotopy square -/

set_option maxHeartbeats 400000
noncomputable section
open CategoryTheory

namespace HodgeLean.Foundations.Program.G34Native

/-- A commuting loop square gives conjugate classes after adjoining any two stems. -/
theorem peripheral_loop_square_conjugacy {X : Type} [TopologicalSpace X]
    {o x z : X} (k : Path o x) (l : Path o z) (c : Path x x) (d : Path z z)
    (a : Path x z) (h : (c.trans a).Homotopic (a.trans d)) :
    IsConj (FundamentalGroup.fromPath ⟦k.trans (c.trans k.symm)⟧)
      (FundamentalGroup.fromPath ⟦l.trans (d.trans l.symm)⟧) := by
  let K : FundamentalGroupoid.mk o ⟶ FundamentalGroupoid.mk x := ⟦k⟧
  let L : FundamentalGroupoid.mk o ⟶ FundamentalGroupoid.mk z := ⟦l⟧
  let A : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk z := ⟦a⟧
  let C : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk x := ⟦c⟧
  let D : FundamentalGroupoid.mk z ⟶ FundamentalGroupoid.mk z := ⟦d⟧
  have hs : C ≫ A = A ≫ D := Quotient.sound h
  let u : FundamentalGroup X o := End.of (K ≫ A ≫ Groupoid.inv L)
  apply isConj_iff.mpr
  refine ⟨u, ?_⟩
  apply End.ext
  change Groupoid.inv (K ≫ A ≫ Groupoid.inv L) ≫
    (K ≫ C ≫ Groupoid.inv K) ≫ (K ≫ A ≫ Groupoid.inv L) =
    L ≫ D ≫ Groupoid.inv L
  simp only [Groupoid.inv_eq_inv] at *
  simp only [IsIso.inv_comp, IsIso.inv_inv, Category.assoc, IsIso.inv_hom_id_assoc,
    IsIso.hom_inv_id_assoc]
  rw [← Category.assoc C A, hs]
  simp only [Category.assoc, IsIso.inv_hom_id_assoc]

#print axioms peripheral_loop_square_conjugacy

end HodgeLean.Foundations.Program.G34Native
