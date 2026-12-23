module
-- shake: keep-all

public import Mathlib.Topology.Covering.Basic
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalSheetDefs
import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalTopologyProofs

/-! Implication from the topology of the moving branch complement to the global sheet covering.
This supplies the covering premise of the printed common window. -/

public section

open HodgeLean.Foundations.Program HodgeLean.Foundations.Library.Hurwitz

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalSheet

/-- The projection from the path-subgroup total over the full moving complement is a covering.
Source: the covering check in `MarkedFullBaseGlobalTopologyChecks`,
using `PathSubgroupCover.projection_isCoveringMap` and `openSubset_loopNullNeighborhood`. -/
theorem global_projection_isCoveringMap : IsCoveringMap projection :=
  global_projection_isCoveringMap_aux

example (b : boundary_punctured 17)
    (p : Path.Homotopic.Quotient referenceConfiguration (MarkedFullBaseDescent.infinitySection b)) :
    (projection (PathSubgroupCover.sheet sheetSubgroup p)).val = (b, OnePoint.infty) :=
  rfl

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalSheet
