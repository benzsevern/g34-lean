module

public import HodgeLean.Foundations.Program.G34Native.SupplierChartData
public import HodgeLean.Foundations.Program.SchoenCycleGeometryChecks
public import HodgeLean.Foundations.Program.SupplierChartDefs

/-! # Supplier-chart retype of `SchoenCycleGeometryChecks`
Group-generic copies, over `S : SupplierChartData G`, of the declarations of
`HodgeLean.Foundations.Program.SchoenCycleGeometryChecks` that are stated over `g32p_Supplier`. The proofs are the
originals with the supplier retyped; the originals are unchanged.
-/

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs
open scoped BigOperators
namespace HodgeLean.Foundations.Program.SupplierTower

open HodgeLean.Foundations.Program

/-- Every residual translation is represented by the specified first-coordinate lift.
Source: Schoen (1988), §1, p. 5, the map δ. -/
theorem s2_check_delta_sum {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (h : ℕ) (hh : 0 < h)
    (t : ZMod S.m) : ∑ i, supplierChart_s2_delta S h hh t i = t := by
  classical
  simp [supplierChart_s2_delta]

end HodgeLean.Foundations.Program.SupplierTower
