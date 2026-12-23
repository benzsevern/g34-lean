module

public import HodgeLean.Foundations.Program.G34Native.PeripheralCellHomeomorph
public import HodgeLean.Foundations.Program.G34Native.PeripheralBasedHomeomorph

@[expose] public section

/-! # Marked points and actual arcs under the cell coordinate homeomorphism -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

variable {r : ℕ} {b d : Fin r → OnePoint ℂ}
  {y : {z : OnePoint ℂ // z ∉ Set.range b}}
  {z : {w : OnePoint ℂ // w ∉ Set.range d}}
  {δ : Fin r → FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y}
  {ε : Fin r → FundamentalGroup ((Set.range d)ᶜ : Set (OnePoint ℂ)) z}

/-- The coordinate homeomorphism maps each labelled puncture and both regular
vertices to their retained counterparts. -/
theorem peripheral_cell_homeomorph_marked (hr : 0 < r)
    (C : PeripheralBaseCells b y δ) (D : PeripheralBaseCells d z ε) :
    (∀ i, peripheralCellCoordinateHomeomorph hr C D (b i) = d i) ∧
      peripheralCellCoordinateHomeomorph hr C D (y : OnePoint ℂ) = z ∧
      peripheralCellCoordinateHomeomorph hr C D (C.other : OnePoint ℂ) = D.other := by
  let E := peripheralCellCoordinateHomeomorph hr C D
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have hv := peripheral_cell_homeomorph_vertex hr C D
      (Sum.inr (Sum.inr ⟨i, QuotientGroup.mk (1 : Unit)⟩))
    exact (congrArg E (C.branch_vertex i)).symm.trans (hv.trans (D.branch_vertex i))
  · have hv := peripheral_cell_homeomorph_vertex hr C D (Sum.inl ())
    exact (congrArg E C.first_vertex).symm.trans (hv.trans D.first_vertex)
  · have hv := peripheral_cell_homeomorph_vertex hr C D (Sum.inr (Sum.inl ()))
    exact (congrArg E C.other_vertex).symm.trans (hv.trans D.other_vertex)

/-- The actual retained arcs are mapped pointwise, with their original parameters. -/
theorem peripheral_cell_homeomorph_arc (hr : 0 < r)
    (C : PeripheralBaseCells b y δ) (D : PeripheralBaseCells d z ε)
    (i : Fin r) (t : unitInterval) :
    peripheralCellCoordinateHomeomorph hr C D (C.arc i t : OnePoint ℂ) =
      (D.arc i t : OnePoint ℂ) := by
  calc
    _ = peripheralCellCoordinateHomeomorph hr C D
        (C.base.edge (Sum.inr (Sum.inl (i, ()))) t) :=
      congrArg (peripheralCellCoordinateHomeomorph hr C D) (C.arc_projection i t)
    _ = D.base.edge (Sum.inr (Sum.inl (i, ()))) t :=
      peripheral_cell_homeomorph_edge hr C D _ t
    _ = _ := (D.arc_projection i t).symm

end HodgeLean.Foundations.Program.G34Native
