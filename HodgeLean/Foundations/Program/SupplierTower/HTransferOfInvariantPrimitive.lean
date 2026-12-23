module

public import HodgeLean.Foundations.Program.G34Native.SupplierSchoenRouteDefs
public import HodgeLean.Foundations.Program.SchoenTransferQuotientLinear

/-! # The generic unit L6 in a G32-free module

* `supplierHTransferOfInvariantPrimitive_holds`: the generic unit L6
  (`SupplierHTransferOfInvariantPrimitive`) holds for every finite group and chart. Copy, unchanged, of
  `HodgeLean.Foundations.Program.G32SchoenRoute.supplierHTransferOfInvariantPrimitive_holds`, whose module
  imports G32Native files. The proof uses only `s4_quotientPullback_polynomial_kernel` and
  `s4_quotientPullback_fixed` (`SchoenTransferQuotientLinear.lean`), whose statements mention no G32 type.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations
open scoped BigOperators Manifold ContDiff TensorProduct CategoryTheory.MonObj

namespace HodgeLean.Foundations.Program.SupplierTower

open HodgeLean.Foundations.Program HodgeLean.Foundations.Program.SupplierSchoenRoute

attribute [local instance] SupplierCyclicChartTower.integralY
  SupplierCyclicChartTower.smoothY SupplierCyclicChartTower.projectiveY
  SupplierCyclicChartTower.integralZ SupplierCyclicChartTower.smoothZ
  SupplierCyclicChartTower.projectiveZ SupplierCyclicChartTower.integralW
  SupplierCyclicChartTower.projectiveW SupplierCyclicChartTower.integralB
  SupplierCyclicChartTower.smoothB SupplierCyclicChartTower.projectiveB
  SupplierCyclicChartTower.finiteQ SupplierCyclicChartTower.finiteGamma
  SupplierCyclicChartTower.finiteBeta

set_option maxRecDepth 8000 in
/-- **L6 (generic).** The `q₀`-pullback of the `Φ_m`-kernel of `d₀^*` lies in the space `U`
(`supplierChart_invariantPrimitive`), so `U ⊆` cycle span gives `htransfer`. The chart form of
`s4_quotient_primitive_image_le` in degree `2k` on the power `h + 1`. Copy of
`G32SchoenRoute.supplierHTransferOfInvariantPrimitive_holds`, unchanged.
Source: Schoen, Compositio Math. 65 (1988), §1, Lemmas 1.1-1.2;
`s4_quotient_primitive_image_le` (`SchoenTransferQuotientLinear.lean`). -/
theorem supplierHTransferOfInvariantPrimitive_holds : SupplierHTransferOfInvariantPrimitive := by
  intro G _ _ n h D S R k _hk _hdegree _ _ _ hU
  refine le_trans (?_ : _ ≤ supplierChart_invariantPrimitive R k) hU
  intro z hz
  refine ⟨s4_quotientPullback_polynomial_kernel R.q₀ _ R.d₀.hom R.generator.symm (2 * k) _ hz,
    ?_⟩
  obtain ⟨x, _, rfl⟩ := hz
  refine (Submodule.mem_iInf _).mpr fun v => (Submodule.mem_iInf _).mpr fun σ => ?_
  refine LinearMap.mem_ker.mpr ?_
  rw [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  exact s4_quotientPullback_fixed R.q₀ _ (R.q_invariant v.val σ v.property) (2 * k) x

#print axioms supplierHTransferOfInvariantPrimitive_holds

end HodgeLean.Foundations.Program.SupplierTower
