module

public import HodgeLean.Foundations.Program.SchoenTransferE1
public import HodgeLean.Foundations.Program.CyclotomicWeil
public import Mathlib.LinearAlgebra.ExteriorPower.Pairing
public import HodgeLean.Foundations.Program.G34Native.SupplierChartData
public import HodgeLean.Foundations.Program.SupplierChartDefs
public import HodgeLean.Foundations.Program.SchoenTransferE2ChainDefs

@[expose] public section

/-! # Supplier-chart retype of `SchoenTransferE2ChainDefs`
Group-generic copies, over `S : SupplierChartData G`, of `s4_e2_curveSpace` from
`HodgeLean.Foundations.Program.SchoenTransferE2ChainDefs`, which are stated over `g32p_Supplier`. The proofs are the
originals with the supplier retyped; the originals are unchanged.
-/
noncomputable section
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open scoped TensorProduct BigOperators
open HodgeLean.RealDefs HodgeLean.Adapters HodgeLean.Foundations
namespace HodgeLean.Foundations.Program.SupplierTower

open HodgeLean.Foundations.Program

/-- The intrinsic primitive curve space for a specified inverse residual character.
Source: Schoen (1988), Lemmas 1.1–1.2, pp. 5–6; Remark 1.4, pp. 6–7. -/
def s4_e2_curveSpace {G : Type} [Group G] [Finite G] (S : SupplierChartData G) (Y : Over (Spec ↧ℂ))
    [IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    (a : (S.H ⧸ S.χ.ker) → (Y ⟶ Y))
    (e : (S.H ⧸ S.χ.ker) ≃* Multiplicative (ZMod S.m))
    (t : cyc_Field S.m →ₐ[ℚ] ℂ) : Submodule ℂ (ℂ ⊗[ℚ] HQ Y 1) :=
  (LinearMap.ker (Polynomial.aeval
    (homPullback (a (e.symm (Multiplicative.ofAdd 1))) 1)
    (Polynomial.cyclotomic S.m ℚ))).baseChange ℂ ⊓
    ⨅ u : S.H, Module.End.eigenspace
      ((homPullback (a ((QuotientGroup.mk u)⁻¹)) 1).baseChange ℂ)
      (t (SupplierDeterminant.supplier_fieldValue S u))

#print axioms SupplierTower.s4_e2_curveSpace

end HodgeLean.Foundations.Program.SupplierTower
