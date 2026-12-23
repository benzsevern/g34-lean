module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStemBaseTransport

@[expose] public section

/-! # Associativity of two successive changes of loop base point -/
set_option maxHeartbeats 400000
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Program.G34Native

/-- Two successive stem transports equal transport along the concatenated stem. -/
theorem peripheral_nested_loop_transport {X : Type} [TopologicalSpace X]
    {o v z : X} (t : Path o v) (q : Path v z) (c : Path z z) :
    (t.trans ((q.trans (c.trans q.symm)).trans t.symm)).Homotopic
      ((t.trans q).trans (c.trans (t.trans q).symm)) := by
  suffices heq : (⟦t.trans ((q.trans (c.trans q.symm)).trans t.symm)⟧ :
      Path.Homotopic.Quotient o o) = ⟦(t.trans q).trans (c.trans (t.trans q).symm)⟧ from
    Quotient.exact heq
  let T : FundamentalGroupoid.mk o ⟶ FundamentalGroupoid.mk v := ⟦t⟧
  let Q : FundamentalGroupoid.mk v ⟶ FundamentalGroupoid.mk z := ⟦q⟧
  let C : FundamentalGroupoid.mk z ⟶ FundamentalGroupoid.mk z := ⟦c⟧
  change T ≫ ((Q ≫ C ≫ Groupoid.inv Q) ≫ Groupoid.inv T) =
    (T ≫ Q) ≫ C ≫ Groupoid.inv (T ≫ Q)
  simp [Groupoid.inv_eq_inv, Category.assoc]

end HodgeLean.Foundations.Program.G34Native
