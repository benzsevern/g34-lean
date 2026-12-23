module

public import HodgeLean.Foundations.Program.SupplierTower.SupplierTowerZeroNormalEuler

/-!
# The generic L5a-b holder (unit U-L5a-b.3)

`supplierChartZeroExportsOfTower_holds : SupplierChartZeroExportsOfTower`, for every group and chart: on a
tower with no blow-ups and the genus count, the zero-pair geometry (`supplierTowerZeroGeometry_exists`), its
component class (`supplierTowerZeroClass_exists`), the signed normal Euler row from the comparison
(`supplierTowerZero_signed_of_comparison`, unit U-L5a-b.1, fed by `supplierTowerZero_normalEuler_comparison`,
unit U-L5a-b.2) and the assembly `supplierTower_zeroExports_of_signed` give the U17 exports.
Follows `g32SchoenRoute_zeroExportsOfTower_aux`, with `S.toChart ↦ S`; it is not imported.
The contract check against `Prop46.markedSchoenInput_of_route` is in
`HodgeLean.Papers.G34.Assembly.Prop46SchoenZeroExportsChecks`.
-/

@[expose] public section

noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 400000

open CategoryTheory AlgebraicGeometry
open HodgeLean.Adapters HodgeLean.RealDefs

namespace HodgeLean.Foundations.Program.SupplierTower

open HodgeLean.Foundations.Program

attribute [local instance] SupplierCyclicChartTower.integralY
  SupplierCyclicChartTower.smoothY SupplierCyclicChartTower.projectiveY
  SupplierCyclicChartTower.integralZ SupplierCyclicChartTower.smoothZ
  SupplierCyclicChartTower.projectiveZ SupplierCyclicChartTower.integralW
  SupplierCyclicChartTower.projectiveW SupplierCyclicChartTower.integralB
  SupplierCyclicChartTower.smoothB SupplierCyclicChartTower.projectiveB
  SupplierCyclicChartTower.integralC SupplierCyclicChartTower.smoothC
  SupplierCyclicChartTower.projectiveC
  SupplierCyclicChartTower.finiteQ SupplierCyclicChartTower.finiteGamma
  SupplierCyclicChartTower.finiteBeta SupplierCyclicChartTower.finiteP
  SupplierTowerZeroGeometry.integralQ SupplierTowerZeroGeometry.projectiveQ
  SupplierTowerZeroGeometry.smoothQ SupplierTowerZeroGeometry.immersion

set_option maxRecDepth 4000 in
/-- **L5a-b (U17 application), the holder.** On a tower with `R.r = 0`, `0 < k`, `h + 1 = 2k` and the
genus count, with an Abel-map frame `(A, coords, f, hf)`, the tower carries the U17 exports
`SupplierChartZeroExports R k`. The exponent bounds are not used. Source: Schoen, Compositio Math. 65
(1988), §2 and Lemma 2.6 (citation not checked against the text); G32 v1.0.1 steps 10-13
(`jointSelectedZeroGeometry_exists`, `jointSelectedZeroClass_exists`,
`jointSelectedZeroSigned_projective`, `jointZeroPairNative_of_signed`; template). -/
theorem supplierChartZeroExportsOfTower_holds : SupplierSchoenRoute.SupplierChartZeroExportsOfTower := by
  intro G _ _ n h D S R k hk hdegree A _ _ _ _ _ coords f _hexp hgenus hf hr
  have hU := supplierTowerZeroGeometry_exists S R k hdegree hgenus hr
  obtain ⟨U⟩ := hU
  have hC := supplierTowerZeroClass_exists S R k hdegree U
  obtain ⟨c, hc⟩ := hC
  haveI : Smooth U.Q.hom := SmoothOfRelativeDimension.smooth k U.Q.hom
  have hSigned : SupplierTowerZeroSigned S R k hdegree U c :=
    supplierTowerZero_signed_of_comparison k hk U.eQ U.ι c hc
      (supplierTowerZero_normalEuler_comparison S R k hdegree U c hc)
  exact supplierTower_zeroExports_of_signed S R k hk hdegree A coords f hf U c hc hSigned

#print axioms supplierChartZeroExportsOfTower_holds

end HodgeLean.Foundations.Program.SupplierTower
