module

public import HodgeLean.Papers.G34.MarkedSupplierChartModelsProofs
public import HodgeLean.Papers.G34.MarkedSupplierCurveModels
public import HodgeLean.Papers.G34.Assembly.Prop46SchoenBridge

@[expose] public section

/-! # Curve models and branch enumeration of the marked suppliers as tower records (unit G3a)

At the marked cover `cover s = markedPrintedGeometricPrymFamily.cover s` and the retained chart
`chart b = OrderedSupplierRank.chart b`.

Claimed:
* `markedSupplierChartCurveModels s b : SupplierChartCurveModels (cover s) (chart b)`: G1's
  chosen record `markedSupplierCurveModels s b` as the tower record.
* `markedSupplierChartBranch_nonempty s b M`: every curve-model record at `(s, b)` has a branch
  enumeration (from G2's `markedSupplierBranchEnumeration` through
  `markedSupplierBranch_tower_fields`, with the record's own charts).
* `markedSupplierChartBranch s b`: one chosen branch enumeration of
  `markedSupplierChartCurveModels s b`.
* `markedSupplierCurveModels_holds`, `markedSupplierBranchEnumeration_holds`: the bridge's unit
  propositions `Prop46.MarkedSupplierCurveModels` (G1) and
  `Prop46.MarkedSupplierBranchEnumeration` (G2), the first two arguments of
  `markedSupplierTowerValue_of_units` (consumer: unit G3).

Not claimed: the pairing (G4), the prefix (U1), the normalization tower (U2), the genus count
(GG), the tower value itself (G3).
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Papers HodgeLean.Foundations.Program
open scoped Manifold ContDiff

namespace HodgeLean.Papers.G34
open HodgeLean.Foundations.Program.G34Native
open MarkedSupplierProjectors

/-- G1's chosen curve models of the retained supplier `b` on the marked cover `s`, as the tower
record `SupplierChartCurveModels`. Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1, TeX lines 228 and
251 (checked against source); `markedSupplierCurveModels`, `SupplierCurveModels.toChartCurveModels`.
-/
def markedSupplierChartCurveModels (s : PrintedCoverIndex) (b : support) :
    SupplierChartCurveModels (markedPrintedGeometricPrymFamily.cover s)
      (OrderedSupplierRank.chart b) :=
  (markedSupplierCurveModels s b).toChartCurveModels

example (s : PrintedCoverIndex) (b : support) :
    (markedSupplierChartCurveModels s b).qC = (markedSupplierCurveModels s b).qC := rfl

/-- Every curve-model record of the retained supplier `b` on the marked cover `s` has a branch
enumeration whose exponents are the chart's. Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1, TeX
lines 234 and 254 (branch data of `C' → C/H'`, every exponent `m/2`; checked against source);
`markedSupplierBranchEnumeration`, `markedSupplierBranch_tower_fields`. -/
theorem markedSupplierChartBranch_nonempty (s : PrintedCoverIndex) (b : support)
    (M : SupplierChartCurveModels (markedPrintedGeometricPrymFamily.cover s)
      (OrderedSupplierRank.chart b)) :
    Nonempty (SupplierChartBranchEnumeration M) :=
  markedSupplierChartBranch_nonempty_aux s b M

/-- A chosen branch enumeration of the tower record `markedSupplierChartCurveModels s b`. One
`Classical.choice`; its fields are characterised by `markedSupplierChartBranch_coarsen_injective`
and `markedSupplierChartBranch_rotation`.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1, TeX line 234 (checked against source);
`markedSupplierChartBranch_nonempty`. -/
def markedSupplierChartBranch (s : PrintedCoverIndex) (b : support) :
    SupplierChartBranchEnumeration (markedSupplierChartCurveModels s b) :=
  Classical.choice (markedSupplierChartBranch_nonempty s b _)

/-- The chosen branch points lie over distinct points of `C/H`.
Source: field `branch_injective` of `SupplierChartBranchEnumeration` and the square `p_square`. -/
theorem markedSupplierChartBranch_coarsen_injective (s : PrintedCoverIndex) (b : support) :
    Function.Injective (fun i ↦ rsq_coarsen (OrderedSupplierRank.chart b).χ.ker
      ((markedSupplierChartBranch s b).y i)) := by
  intro i j hij
  apply (markedSupplierChartBranch s b).branch_injective
  have hij' : rsq_coarsen (OrderedSupplierRank.chart b).χ.ker ((markedSupplierChartBranch s b).y i) =
      rsq_coarsen (OrderedSupplierRank.chart b).χ.ker ((markedSupplierChartBranch s b).y j) := hij
  change Point.map (markedSupplierChartCurveModels s b).p₀
      ((markedSupplierChartCurveModels s b).eY ((markedSupplierChartBranch s b).y i)) =
    Point.map (markedSupplierChartCurveModels s b).p₀
      ((markedSupplierChartCurveModels s b).eY ((markedSupplierChartBranch s b).y j))
  rw [(markedSupplierChartCurveModels s b).p_square, (markedSupplierChartCurveModels s b).p_square,
    hij']

/-- The chosen rotations carry the chart's exponents.
Source: field `rotation` of `SupplierChartBranchEnumeration`. -/
theorem markedSupplierChartBranch_rotation (s : PrintedCoverIndex) (b : support)
    (i : Fin (supplier_chart_exponents (OrderedSupplierRank.chart b)).length) :
    QuotientGroup.quotientKerEquivOfSurjective (OrderedSupplierRank.chart b).χ
        (OrderedSupplierRank.chart b).surjective ((markedSupplierChartBranch s b).rot i) =
      Multiplicative.ofAdd ((supplier_chart_exponents (OrderedSupplierRank.chart b))[i] :
        ZMod (OrderedSupplierRank.chart b).m) :=
  ((markedSupplierChartBranch s b).rotation i).2

/-- **G1 of the Schoen bridge.** Curve models exist at every marked cover and retained chart.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1, TeX lines 228 and 251 (checked against source);
`markedSupplierChartCurveModels`. -/
theorem markedSupplierCurveModels_holds : Prop46.MarkedSupplierCurveModels :=
  fun s b ↦ ⟨markedSupplierChartCurveModels s b⟩

/-- **G2 of the Schoen bridge.** Every curve-model record at every marked cover and retained
chart has a branch enumeration.
Source: G34 v1.5 (weil-qsqrt3-v1.5.tex), §4.1, TeX line 234 (checked against source);
`markedSupplierChartBranch_nonempty`. -/
theorem markedSupplierBranchEnumeration_holds : Prop46.MarkedSupplierBranchEnumeration :=
  fun s b M ↦ markedSupplierChartBranch_nonempty s b M

end HodgeLean.Papers.G34
