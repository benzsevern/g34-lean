module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardEdgeCells
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardTriangleCells
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardPaths
public import HodgeLean.Foundations.Program.G34Native.PeripheralBaseCellsDefs

@[expose] public section

/-! # Concrete peripheral base cells on the arbitrary-rank standard sphere -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- All standard sphere characteristic maps and their literal based adjacent-arc tuple. -/
def peripheralStandardBaseCells (n : ℕ) :
    PeripheralBaseCells (peripheralStandardBranch n) (peripheralStandardBase n)
      (peripheralStandardTuple n) where
  base := peripheralStandardDelta n
  injective_vertices := peripheral_standard_vertices_injective n
  edge_cells := peripheral_standard_edge_cells n
  triangle_cells := peripheral_standard_triangle_cells n
  first_vertex := (peripheral_standard_vertex_coordinates n).1
  branch_vertex i := (peripheral_standard_vertex_coordinates n).2.2 i _
  interior_avoid τ a ha := peripheral_standard_triangle_avoids n τ a ha
  other := peripheralStandardOther n
  other_vertex := (peripheral_standard_vertex_coordinates n).2.1
  arc := peripheralStandardPath n
  arc_projection := peripheral_standard_path_projection n
  arc_class _ := rfl

#print axioms peripheralStandardBaseCells
end HodgeLean.Foundations.Program.G34Native
