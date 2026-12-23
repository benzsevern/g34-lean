module

public import HodgeLean.Foundations.Program.G34Native.PeripheralBasedHomeomorph
public import HodgeLean.Foundations.Program.G34Native.PeripheralEdgeTransport

@[expose] public section

/-! # Transport of all peripheral cell data at the fixed base point -/

set_option maxHeartbeats 400000
noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

/-- Transport all characteristic maps and arcs by one based sphere homeomorphism.
Source: Hatcher, Algebraic Topology, §§1.3, 2.2; invariance of characteristic maps. -/
def PeripheralBaseCells.transport {r : ℕ} {b : Fin r → OnePoint ℂ}
    {y : {z : OnePoint ℂ // z ∉ Set.range b}}
    {γ : Fin r → FundamentalGroup ((Set.range b)ᶜ : Set (OnePoint ℂ)) y}
    (B : PeripheralBaseCells b y γ) (E : PeripheralBasedHomeomorph b y) :
    PeripheralBaseCells b y (fun i => E.induced (γ i)) where
  base := peripheralDeltaMap B.base ⟨E.sphere, E.sphere.continuous⟩
  injective_vertices := E.sphere.injective.comp B.injective_vertices
  edge_cells := peripheralDeltaMap_edge_cells B.base E.sphere B.edge_cells
  triangle_cells := peripheralDeltaMap_triangle_cells B.base E.sphere B.triangle_cells
  first_vertex := by
    change E.sphere (B.base.vert (Sum.inl ())) = (y : OnePoint ℂ)
    rw [B.first_vertex]
    exact E.base
  branch_vertex i := by
    change E.sphere (B.base.vert _) = b i
    rw [B.branch_vertex]
    exact E.branch i
  interior_avoid τ a ha := by
    rintro ⟨i, hi⟩
    apply B.interior_avoid τ a ha
    exact ⟨i, E.sphere.injective ((E.branch i).trans hi)⟩
  other := E.punctured B.other
  other_vertex := congrArg E.sphere B.other_vertex
  arc i := ((B.arc i).map E.punctured.continuous).cast E.punctured_base.symm rfl
  arc_projection i t := congrArg E.sphere (B.arc_projection i t)
  arc_class i :=
    (peripheral_adjacent_class_mapOfEq (B.arc i) (B.arc (finRotate r i))
      ⟨E.punctured, E.punctured.continuous⟩ E.punctured_base).trans
      (congrArg E.induced (B.arc_class i))

#print axioms PeripheralBaseCells.transport

end HodgeLean.Foundations.Program.G34Native
