module

public import HodgeLean.Foundations.Program.G34Native.SupplierChartData
public import HodgeLean.Foundations.Program.SchoenPowerComplexPoints
public import HodgeLean.Foundations.Program.SupplierChartDefs

/-! # Supplier-chart retype of `SchoenPowerComplexPoints`
Group-generic copies, over `S : SupplierChartData G`, of the declarations of
`HodgeLean.Foundations.Program.SchoenPowerComplexPoints` that are stated over `g32p_Supplier`. The proofs are the
originals with the supplier retyped; the originals are unchanged.
-/

@[expose] public section

noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs
namespace HodgeLean.Foundations.Program.SupplierTower

open HodgeLean.Foundations.Program

/-- Actual translated-permutation actions have the prescribed coordinate formula on retained complex point tuples. -/
theorem s2_powerComplexPointEquiv_action {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y : Over (Spec ↧ℂ))
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m)) (h : ℕ)
    (v : Fin h → ZMod S.m) (σ : Equiv.Perm (Fin h))
    (x : ComplexPoint (g3_power Y h)) (i : Fin h) :
    s2_powerComplexPointEquiv Y h (Point.map (supplierChart_s2_action S Y a e h v σ) x) i =
      Point.map (a (e.symm (.ofAdd (v i)))) (s2_powerComplexPointEquiv Y h x (σ.symm i)) := by
  change (x ≫ supplierChart_s2_action S Y a e h v σ) ≫ g3_proj Y h i =
    (x ≫ g3_proj Y h (σ.symm i)) ≫ a (e.symm (.ofAdd (v i)))
  rw [Category.assoc, supplierChart_s2_action, s2_check_lift_proj, ← Category.assoc]

end HodgeLean.Foundations.Program.SupplierTower
