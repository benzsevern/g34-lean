module
-- shake: keep-all

public import HodgeLean.Papers.G34.Assembly.Prop46SchoenBridge
public import HodgeLean.Papers.G34.MarkedSupplierChartModels
public import HodgeLean.Papers.G34.MarkedSupplierBranchEnumeration
public import HodgeLean.Papers.G34.MarkedSupplierQuotientGenus
public import HodgeLean.Papers.G34.MarkedSupplierChartPairing
public import HodgeLean.Foundations.Program.G34Native.SupplierChartPrefixOfModels
public import HodgeLean.Foundations.Program.G34Native.SupplierChartNormalizationOfPrefix
public import HodgeLean.Papers.G34.Assembly.Prop46SchoenAbelRange
public import HodgeLean.Papers.G34.Assembly.Prop46SchoenGeneratorTwist
public import HodgeLean.Foundations.Program.G34Native.SupplierSchoenRouteTwist
public import HodgeLean.Foundations.Program.SupplierTower.SchoenPositiveExportsOfTower
public import HodgeLean.Foundations.Program.SupplierTower.TowerCurveCycles
public import HodgeLean.Foundations.Program.SupplierTower.SchoenZeroExportsOfTower
public import HodgeLean.Foundations.Program.SupplierTower.SchoenZeroCurveCycles
public import HodgeLean.Foundations.Program.SupplierTower.HTransferOfInvariantPrimitive

/-!
# Schoen final (S1): `MarkedSchoenInput` from the holders

`Prop46.markedSchoenInput_of_route` applied to its 15 inputs, in binder order.
No `*Checks` module is imported: `hG2half` and `hG2genus` are the one-line bodies of
`MarkedSchoenTowerChecks.markedSupplierHalfExponents_holds` and
`MarkedTowerSlicedComponentChecks.markedSupplierGenusCount_bridge`, and `hG4` is
`markedSupplierChartPairing_nonempty`. `hL6` is the `SupplierTower` holder.

`r = 0`: `hr` is local to the `by_cases hr : R.r = 0` inside `supplier_htransfer_of_units`
(`G34Native/SupplierSchoenRoute.lean`), never a binder of this statement or of the final; the
holders cover both branches for every tower. No marked row with `R.r = 0` is exhibited in Lean;
the only witness of that branch is TeX row 54 (`ex:supplier`, weil-qsqrt3-v1.5.tex l.552-555).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations HodgeLean.Foundations.Program
open HodgeLean.Papers

namespace HodgeLean.Foundations.Program.G34Native.Prop46

open HodgeLean.Papers.G34 MarkedSupplierProjectors
open HodgeLean.Foundations.Program.SupplierSchoenRoute

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- **Schoen final (S1).** Lemma 4.4 at the selected quotients, in the narrow form Proposition 4.6
uses, with every unit of the adaptation route supplied: G1, G2 (enumeration, `m/2` exponents, genus
count), G4, L2, L3 (hence the tower value `hT` and the common choice `markedSchoenTowers hT`), G5, G7
(generator twist, twist invariance), L4b, L4c, L5a-b, L5c and L6.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), Lemma 4.4 (`lem:schoen`, lines 244-252) and Lemma
`lem:schoenR` (lines 258-264); Schoen, Compositio Math. 65 (1988), Theorem 2.0 and Corollary 3.1
(as quoted in weil-qsqrt3-v1.5.tex l.248-250); `markedSchoenInput_of_route`. -/
public theorem markedSchoenInput_holds : MarkedSchoenInput :=
  markedSchoenInput_of_route
    HodgeLean.Papers.G34.markedSupplierCurveModels_holds
    HodgeLean.Papers.G34.markedSupplierBranchEnumeration_holds
    (fun b t ↦ HodgeLean.Papers.G34.markedSupplier_exponent_two_mul b _
      ((supplier_chart_exponents (OrderedSupplierRank.chart b)).getElem_mem t.isLt))
    (fun s j R ↦ HodgeLean.Papers.G34.markedSupplierGenusCount_holds s _ R)
    HodgeLean.Papers.G34.markedSupplierChartPairing_nonempty
    supplierChartPrefixOfModels_holds
    supplierChartNormalizationOfPrefix_holds
    markedComplementAbelRange_holds
    markedComplementGeneratorTwist_holds
    SupplierSchoenRoute.cycAlgebraicTwistInvariant_holds
    SupplierTower.supplierChartPositiveExportsOfTower_holds
    SupplierTower.supplierChartTowerCurveCycles_holds
    SupplierTower.supplierChartZeroExportsOfTower_holds
    SupplierTower.supplierChartZeroCurveCycles_holds
    SupplierTower.supplierHTransferOfInvariantPrimitive_holds

end HodgeLean.Foundations.Program.G34Native.Prop46
