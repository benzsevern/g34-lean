module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStemBaseTransport

@[expose] public section

/-! # Boundary comparison from upper and lower detours -/
set_option maxHeartbeats 400000
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Program.G34Native

/-- Three detour comparisons identify the based circle with the two-cut bigon.
The two real connectors cancel without changing the based loop order. -/
theorem peripheral_boundary_bigon {X : Type} [TopologicalSpace X]
    {o d l₀ r₀ l r v : X}
    (α : Path o l₀) (β : Path l₀ d) (γ : Path o r₀) (δ : Path r₀ d)
    (left : Path l₀ l) (right : Path r₀ r)
    (q : Path o v) (upperLeft : Path v l) (lower : Path l r) (upperRight : Path r v)
    (hleft : (α.trans left).Homotopic (q.trans upperLeft))
    (hlower : (((left.symm.trans β).trans δ.symm).trans right).Homotopic lower)
    (hright : (γ.trans right).Homotopic (q.trans upperRight.symm)) :
    (q.trans ((upperLeft.trans (lower.trans upperRight)).trans q.symm)).Homotopic
      ((α.trans β).trans (γ.trans δ).symm) := by
  suffices heq : (⟦q.trans ((upperLeft.trans (lower.trans upperRight)).trans q.symm)⟧ :
      Path.Homotopic.Quotient o o) = ⟦(α.trans β).trans (γ.trans δ).symm⟧ from
    Quotient.exact heq
  let A : FundamentalGroupoid.mk o ⟶ FundamentalGroupoid.mk l₀ := ⟦α⟧
  let B : FundamentalGroupoid.mk l₀ ⟶ FundamentalGroupoid.mk d := ⟦β⟧
  let C : FundamentalGroupoid.mk o ⟶ FundamentalGroupoid.mk r₀ := ⟦γ⟧
  let D : FundamentalGroupoid.mk r₀ ⟶ FundamentalGroupoid.mk d := ⟦δ⟧
  let L : FundamentalGroupoid.mk l₀ ⟶ FundamentalGroupoid.mk l := ⟦left⟧
  let R : FundamentalGroupoid.mk r₀ ⟶ FundamentalGroupoid.mk r := ⟦right⟧
  let Q : FundamentalGroupoid.mk o ⟶ FundamentalGroupoid.mk v := ⟦q⟧
  let U : FundamentalGroupoid.mk v ⟶ FundamentalGroupoid.mk l := ⟦upperLeft⟧
  let V : FundamentalGroupoid.mk l ⟶ FundamentalGroupoid.mk r := ⟦lower⟧
  let W : FundamentalGroupoid.mk r ⟶ FundamentalGroupoid.mk v := ⟦upperRight⟧
  have hL : A ≫ L = Q ≫ U := Quotient.sound hleft
  have hV : ((Groupoid.inv L ≫ B) ≫ Groupoid.inv D) ≫ R = V := Quotient.sound hlower
  have hR : C ≫ R = Q ≫ Groupoid.inv W := Quotient.sound hright
  have hR' : Groupoid.inv R ≫ Groupoid.inv C = W ≫ Groupoid.inv Q := by
    have h := congrArg Groupoid.inv hR
    simpa [Groupoid.inv_eq_inv] using h
  change Q ≫ (U ≫ V ≫ W) ≫ Groupoid.inv Q =
    (A ≫ B) ≫ Groupoid.inv (C ≫ D)
  calc
    Q ≫ (U ≫ V ≫ W) ≫ Groupoid.inv Q =
        (Q ≫ U) ≫ V ≫ (W ≫ Groupoid.inv Q) := by simp only [Category.assoc]
    _ = (A ≫ L) ≫ (((Groupoid.inv L ≫ B) ≫ Groupoid.inv D) ≫ R) ≫
        (Groupoid.inv R ≫ Groupoid.inv C) := by rw [← hL, ← hV, ← hR']
    _ = (A ≫ B) ≫ Groupoid.inv (C ≫ D) := by
      simp [Groupoid.inv_eq_inv, Category.assoc]

end HodgeLean.Foundations.Program.G34Native
