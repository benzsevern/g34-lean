module

public import HodgeLean.Foundations.Program.SupplierChartDefs
public import HodgeLean.Foundations.Program.SchoenTransferQ3OrbitTopology

/-! # Supplier-chart retype of `SchoenTransferQ3OrbitTopology`
Group-generic copies, over `S : SupplierChartData G`, of `s4_q3_action_reverse_mul` (stated over
`g32p_Supplier` in `HodgeLean.Foundations.Program.SchoenTransferQ3OrbitTopology`). The proofs are the originals with the supplier
retyped (G34 Schoen step b, batch RT-6b); the originals are unchanged.
-/

@[expose] public section

noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters
open scoped BigOperators
namespace HodgeLean.Foundations.Program.SupplierTower

open HodgeLean.Foundations.Program

/-- The original multiplication convention also supplies the reverse convention
because the specified character quotient embeds in a cyclic group. -/
theorem s4_q3_action_reverse_mul {G : Type} [Group G] [Finite G] (S : SupplierChartData G)
    (Y : Over (Spec ↧ℂ)) (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (hamul : ∀ u v, a (u * v) = a u ≫ a v) :
    ∀ u v, a (u * v) = a v ≫ a u := by
  intro u v
  have hcomm : u * v = v * u := e.injective (by
    rw [map_mul, map_mul, mul_comm])
  rw [hcomm, hamul]

end HodgeLean.Foundations.Program.SupplierTower
