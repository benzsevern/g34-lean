module

public import HodgeLean.Papers.G34.MarkedSupplierBranchEnumerationChecks
public import HodgeLean.Foundations.Program.G34Native.SupplierChartModelsAdapter

@[expose] public section

/-! # Proofs for `HodgeLean.Papers.G34.MarkedSupplierChartModels` -/

noncomputable section
set_option maxHeartbeats 400000
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Papers HodgeLean.Foundations.Program
open scoped Manifold ContDiff

namespace HodgeLean.Papers.G34
open HodgeLean.Foundations.Program.G34Native
open MarkedSupplierProjectors

theorem markedSupplierChartBranch_nonempty_aux (s : PrintedCoverIndex) (b : support)
    (M : SupplierChartCurveModels (markedPrintedGeometricPrymFamily.cover s)
      (OrderedSupplierRank.chart b)) :
    Nonempty (SupplierChartBranchEnumeration M) := by
  letI := M.chartY
  letI := M.manifoldY
  obtain ⟨y, rot, hinj, hrot, hbr⟩ :=
    MarkedSupplierBranchEnumerationChecks.markedSupplierBranch_tower_fields s b
      (supplierChartCurveModels_proj_holomorphic_aux M)
      (supplierChartCurveModels_action_holomorphic_aux M) M.Y M.Z M.eY M.eZ M.p₀ M.p_square
  exact ⟨{ y := y, rot := rot, branch_injective := hinj, rotation := hrot, branch := hbr }⟩

end HodgeLean.Papers.G34
