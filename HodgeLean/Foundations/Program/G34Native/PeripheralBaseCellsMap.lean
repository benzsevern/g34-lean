module

public import HodgeLean.Foundations.Program.G34Native.PeripheralBaseCellsDefs
public import HodgeLean.Foundations.Program.G34Native.PeripheralArcTransport
public import HodgeLean.Foundations.Program.G34Native.PeripheralEdgeTransport

@[expose] public section

/-! # Transport of peripheral base cells between labelled configurations -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Move all cell data and based classes together to the image configuration. -/
def PeripheralBaseCells.map {r : ℕ} {b : Fin r → OnePoint ℂ}
    {y : {z : OnePoint ℂ // z ∉ Set.range b}}
    {γ : Fin r → FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y}
    (B : PeripheralBaseCells b y γ) (e : OnePoint ℂ ≃ₜ OnePoint ℂ) :
    PeripheralBaseCells (e ∘ b) (peripheralComplementHomeomorph b e y)
      (fun i => FundamentalGroup.map
        ⟨peripheralComplementHomeomorph b e, (peripheralComplementHomeomorph b e).continuous⟩
        y (γ i)) where
  base := peripheralDeltaMap B.base ⟨e, e.continuous⟩
  injective_vertices := e.injective.comp B.injective_vertices
  edge_cells := peripheralDeltaMap_edge_cells B.base e B.edge_cells
  triangle_cells := peripheralDeltaMap_triangle_cells B.base e B.triangle_cells
  first_vertex := congrArg e B.first_vertex
  branch_vertex i := congrArg e (B.branch_vertex i)
  interior_avoid τ a ha := by
    rintro ⟨i, hi⟩
    exact B.interior_avoid τ a ha ⟨i, e.injective hi⟩
  other := peripheralComplementHomeomorph b e B.other
  other_vertex := congrArg e B.other_vertex
  arc i := (B.arc i).map (peripheralComplementHomeomorph b e).continuous
  arc_projection i t := congrArg e (B.arc_projection i t)
  arc_class i :=
    (peripheral_adjacent_class_map (B.arc i) (B.arc (finRotate r i))
      ⟨peripheralComplementHomeomorph b e, (peripheralComplementHomeomorph b e).continuous⟩).trans
      (congrArg (FundamentalGroup.map
        ⟨peripheralComplementHomeomorph b e, (peripheralComplementHomeomorph b e).continuous⟩ y)
        (B.arc_class i))

#print axioms PeripheralBaseCells.map
end HodgeLean.Foundations.Program.G34Native
