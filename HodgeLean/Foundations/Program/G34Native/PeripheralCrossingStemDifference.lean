module

public import HodgeLean.Foundations.Program.G34Native.PeripheralAnnulusCrossingPath

@[expose] public section

/-! # Exact based stem differences after an annular crossing -/
set_option maxHeartbeats 400000
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Program.G34Native

/-- The difference of a twisted crossing and its original crossing is the retained
boundary circle with the original crossing as its stem. -/
theorem peripheral_crossing_stem_difference {X : Type} [TopologicalSpace X]
    {x y : X} (p q : Path x y) (c : Path y y) (h : (p.trans c).Homotopic q) :
    FundamentalGroup.fromPath ⟦q.trans p.symm⟧ =
      FundamentalGroup.fromPath ⟦p.trans (c.trans p.symm)⟧ := by
  apply congrArg FundamentalGroup.fromPath
  exact Quotient.sound ((h.symm.hcomp (Path.Homotopic.refl p.symm)).trans
    (Path.Homotopic.trans_assoc p c p.symm))

/-- Fixed outer and inner stem portions cancel from the crossing difference,
leaving exactly the annular boundary circle with its retained outer stem. -/
theorem peripheral_crossing_extended_stem_difference {X : Type} [TopologicalSpace X]
    {o x y z : X} (a : Path o x) (p q : Path x y) (b : Path y z)
    (c : Path y y) (h : (p.trans c).Homotopic q) :
    FundamentalGroup.fromPath
      ⟦((a.trans q).trans b).trans ((a.trans p).trans b).symm⟧ =
    FundamentalGroup.fromPath
      ⟦(a.trans p).trans (c.trans (a.trans p).symm)⟧ := by
  let A : FundamentalGroupoid.mk o ⟶ FundamentalGroupoid.mk x := ⟦a⟧
  let P : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y := ⟦p⟧
  let Q : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y := ⟦q⟧
  let B : FundamentalGroupoid.mk y ⟶ FundamentalGroupoid.mk z := ⟦b⟧
  let C : FundamentalGroupoid.mk y ⟶ FundamentalGroupoid.mk y := ⟦c⟧
  have he : P ≫ C = Q := Quotient.sound h
  apply End.ext
  change ((A ≫ Q) ≫ B) ≫ Groupoid.inv ((A ≫ P) ≫ B) =
    (A ≫ P) ≫ C ≫ Groupoid.inv (A ≫ P)
  rw [← he]
  simp [Groupoid.inv_eq_inv, Category.assoc]

end HodgeLean.Foundations.Program.G34Native
