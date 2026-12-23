module

public import HodgeLean.Foundations.Program.G34Native.PeripheralPathSquare

@[expose] public section

/-! # Exact transport of peripheral circles along a homotopy square -/
set_option maxHeartbeats 400000
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Program.G34Native

/-- Adjoining the endpoint connector to the stem retains the literal based class
of a circle transported through a homotopy square. -/
theorem peripheral_loop_square_stem_transport {X : Type} [TopologicalSpace X]
    {o x z : X} (k : Path o x) (c : Path x x) (d : Path z z) (a : Path x z)
    (h : (c.trans a).Homotopic (a.trans d)) :
    FundamentalGroup.fromPath ⟦k.trans (c.trans k.symm)⟧ =
      FundamentalGroup.fromPath ⟦(k.trans a).trans (d.trans (k.trans a).symm)⟧ := by
  let K : FundamentalGroupoid.mk o ⟶ FundamentalGroupoid.mk x := ⟦k⟧
  let C : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk x := ⟦c⟧
  let D : FundamentalGroupoid.mk z ⟶ FundamentalGroupoid.mk z := ⟦d⟧
  let A : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk z := ⟦a⟧
  have hs : C ≫ A = A ≫ D := Quotient.sound h
  apply End.ext
  change K ≫ C ≫ Groupoid.inv K = (K ≫ A) ≫ D ≫ Groupoid.inv (K ≫ A)
  simp only [Groupoid.inv_eq_inv, IsIso.inv_comp, Category.assoc]
  rw [← Category.assoc A D, ← hs]
  simp [Category.assoc]

/-- A continuous square with equal bottom and top endpoint tracks transports its
initial loop to its final loop along that exact endpoint track. -/
theorem peripheral_square_loop_transport {X : Type} [TopologicalSpace X]
    (F : C(unitInterval × unitInterval, X))
    (hend : ∀ t, F (t, 0) = F (t, 1)) {y : X} (c : Path y y)
    (h0 : ∀ t, F (0, t) = c t) :
    ∃ (z : X) (a : Path y z) (d : Path z z),
      (∀ t, a t = F (t, 0)) ∧ (∀ t, d t = F (1, t)) ∧
      (c.trans a).Homotopic (a.trans d) := by
  have hy0 : F (0, 0) = y := (h0 0).trans c.source
  have hy1 : F (0, 1) = y := (h0 1).trans c.target
  let a := ((peripheralSquareHorizontal 0).map F.continuous).cast hy0.symm rfl
  let d := ((peripheralSquareVertical 1).map F.continuous).cast rfl (hend 1)
  have ec : ((peripheralSquareVertical 0).map F.continuous).cast hy0.symm hy1.symm = c := by
    apply Path.ext; funext t; exact h0 t
  have ea : ((peripheralSquareHorizontal 1).map F.continuous).cast hy1.symm (hend 1) = a := by
    apply Path.ext; funext t; exact (hend t).symm
  have h := (peripheral_path_square_boundary F).pathCast hy0.symm (hend 1)
  rw [Path.cast_trans _ _ hy0.symm hy1.symm (hend 1),
    Path.cast_trans _ _ hy0.symm rfl (hend 1), ec, ea] at h
  exact ⟨F (1, 0), a, d, fun _ => rfl, fun _ => rfl, h⟩

end HodgeLean.Foundations.Program.G34Native
