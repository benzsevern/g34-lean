module

public import HodgeLean.Foundations.Program.G34Native.PeripheralCyclicProduct
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

@[expose] public section

/-! # The product relation of cyclic adjacent arcs -/

set_option maxHeartbeats 400000
noncomputable section
open CategoryTheory

namespace HodgeLean.Foundations.Program.G34Native

/-- Adjacent arc classes are differences of their classes relative to any common anchor arc. -/
theorem peripheral_arc_difference {X : Type} [TopologicalSpace X] {x y : X}
    (P Q R : Path x y) :
    FundamentalGroup.fromPath ⟦P.trans Q.symm⟧ =
      (FundamentalGroup.fromPath ⟦Q.trans R.symm⟧)⁻¹ *
        FundamentalGroup.fromPath ⟦P.trans R.symm⟧ := by
  let A : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y := ⟦P⟧
  let B : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y := ⟦Q⟧
  let C : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y := ⟦R⟧
  apply End.ext
  change A ≫ Groupoid.inv B = (A ≫ Groupoid.inv C) ≫ Groupoid.inv (B ≫ Groupoid.inv C)
  simp [Groupoid.inv_eq_inv, Category.assoc]

/-- Cyclic adjacent arcs satisfy the literal reversed-product sphere relation. -/
theorem peripheral_adjacent_arcs_product {X : Type} [TopologicalSpace X] {x y : X}
    {r : ℕ} (hr : 0 < r) (arc : Fin r → Path x y) :
    (List.ofFn (fun i => FundamentalGroup.fromPath
      ⟦(arc i).trans (arc (finRotate r i)).symm⟧)).reverse.prod = 1 := by
  let R := arc ⟨0, hr⟩
  let f : Fin r → FundamentalGroup X x := fun i => FundamentalGroup.fromPath ⟦(arc i).trans R.symm⟧
  have he : (fun i => FundamentalGroup.fromPath ⟦(arc i).trans (arc (finRotate r i)).symm⟧) =
      (fun i => (f (finRotate r i))⁻¹ * f i) := by
    funext i
    exact peripheral_arc_difference (arc i) (arc (finRotate r i)) R
  rw [he]
  exact peripheral_reverse_cyclic_product hr f

#print axioms peripheral_adjacent_arcs_product
#print axioms peripheral_arc_difference

end HodgeLean.Foundations.Program.G34Native
