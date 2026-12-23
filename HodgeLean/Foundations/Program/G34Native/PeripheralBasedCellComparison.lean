module

public import HodgeLean.Foundations.Program.G34Native.PeripheralCellHomeomorphArcs
public import HodgeLean.Foundations.Program.G34Native.PeripheralBasedInverse

@[expose] public section

/-! # A based comparison of the actual retained cell presentations -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

variable {r : ℕ} {b : Fin r → OnePoint ℂ}
  {y : {z : OnePoint ℂ // z ∉ Set.range b}}
  {δ ε : Fin r → FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y}

/-- The coordinate homeomorphism for two retained decompositions on the same
labelled sphere is an actual based sphere representative.
Source: Hatcher, Algebraic Topology, §§1.3, 2.2, based maps and regular cells. -/
def peripheralBasedCellComparison (hr : 0 < r)
    (C : PeripheralBaseCells b y δ) (D : PeripheralBaseCells b y ε) :
    PeripheralBasedHomeomorph b y where
  sphere := peripheralCellCoordinateHomeomorph hr C D
  branch := (peripheral_cell_homeomorph_marked hr C D).1
  base := (peripheral_cell_homeomorph_marked hr C D).2.1

/-- The comparison transports every retained peripheral generator exactly, with
its index and based class unchanged. -/
theorem peripheral_based_cell_comparison_generator (hr : 0 < r)
    (C : PeripheralBaseCells b y δ) (D : PeripheralBaseCells b y ε) (i : Fin r) :
    (peripheralBasedCellComparison hr C D).induced (δ i) = ε i := by
  let E := peripheralBasedCellComparison hr C D
  have hother : E.punctured C.other = D.other :=
    Subtype.ext (peripheral_cell_homeomorph_marked hr C D).2.2
  have harc (j : Fin r) :
      ((C.arc j).map E.punctured.continuous).cast E.punctured_base.symm hother.symm = D.arc j := by
    apply Path.ext
    funext t
    apply Subtype.ext
    exact peripheral_cell_homeomorph_arc hr C D j t
  have hloop :
      (((C.arc i).map E.punctured.continuous).cast E.punctured_base.symm rfl).trans
        (((C.arc (finRotate r i)).map E.punctured.continuous).cast E.punctured_base.symm rfl).symm =
      (D.arc i).trans (D.arc (finRotate r i)).symm := by
    rw [← harc i, ← harc (finRotate r i)]
    rfl
  have hmap := peripheral_adjacent_class_mapOfEq (C.arc i) (C.arc (finRotate r i))
    ⟨E.punctured, E.punctured.continuous⟩ E.punctured_base
  change E.induced (δ i) = ε i
  rw [← C.arc_class i, ← D.arc_class i]
  change FundamentalGroup.mapOfEq ⟨E.punctured, E.punctured.continuous⟩ E.punctured_base _ = _
  rw [← hmap, hloop]

end HodgeLean.Foundations.Program.G34Native
