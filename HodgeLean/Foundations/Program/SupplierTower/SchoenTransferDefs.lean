module

public import HodgeLean.Foundations.Program.SupplierChartDefs
public import HodgeLean.Foundations.Program.SchoenTransferDefs

/-! # Supplier-chart retype of `SchoenTransferDefs`
Group-generic copies, over `S : SupplierChartData G`, of `s4_invariantPrimitive` (stated over
`g32p_Supplier` in `HodgeLean.Foundations.Program.SchoenTransferDefs`). The proofs are the originals with the supplier
retyped (G34 Schoen step b, batch RT-6b); the originals are unchanged.
-/

@[expose] public section

noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint MonoidalCategory
open scoped TensorProduct CategoryTheory.MonObj BigOperators
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations
namespace HodgeLean.Foundations.Program.SupplierTower

open HodgeLean.Foundations.Program

/-- Primitive residual cohomology fixed by permutations and sum-zero deck tuples.
Source: Schoen (1988), §1, Lemmas 1.1–1.2; the space U. -/
def s4_invariantPrimitive {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y : Over (Spec ↧ℂ))
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (h : ℕ) (hh : 0 < h)
    [IsIntegral (g3_power Y h).left] [Smooth (g3_power Y h).hom]
    [IsProjective (g3_power Y h).hom] :
    Submodule ℚ (HQ (g3_power Y h) h) :=
  LinearMap.ker (Polynomial.aeval
    (homPullback (supplierChart_s2_action S Y a e h (supplierChart_s2_delta S h hh 1) 1) h)
    (Polynomial.cyclotomic S.m ℚ)) ⊓
  ⨅ v : {v : Fin h → ZMod S.m // ∑ i, v i = 0},
    ⨅ σ : Equiv.Perm (Fin h),
      LinearMap.ker (homPullback (supplierChart_s2_action S Y a e h v.val σ) h - LinearMap.id)

end HodgeLean.Foundations.Program.SupplierTower
