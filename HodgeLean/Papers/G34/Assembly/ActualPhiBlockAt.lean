module

public import HodgeLean.Papers.G34.Assembly.ActualS2At
public import HodgeLean.Papers.G34.Assembly.JointPeriodAtAnalytic
public import HodgeLean.Papers.G34.Assembly.FlatRetainedMarkAt
public import HodgeLean.Foundations.Program.G34Native.Assembly.PlaneAmendmentWitnessActual
public import HodgeLean.Foundations.Program.G34Native.Assembly.PlaneAmendmentTransversalActual
public import HodgeLean.Foundations.Program.G34Native.Assembly.PlaneAmendmentCompletionActual
public import HodgeLean.Foundations.Program.G34Native.Assembly.PlaneChartTransitionFlat
public import HodgeLean.Foundations.Program.G34Native.Assembly.PlaneChartTransitionActual
public import HodgeLean.Foundations.Program.G34Native.Assembly.FlatPositiveMark

@[expose] public section

/-!
# The Φ-block witness at `pinTransfer prymSlitPin Φ` (PHI-1 wiring unit W2, G5h′ at `Φ`)

Unit G5h′ (`ActualPhiBlockLeray.lean`) restated for a variable flat isomorphism `Φ`:

- `g34_actual_phiBlock_at Φ`: the Φ-block witness at `PinAt Φ`, with no hypotheses beyond `Φ`.
- `g34_actual_amended_of_Cor47_uniform_at Φ`: the witness meets `AmendedTopBinders` at `PinAt Φ`,
  `curvePeriodMarksAt Φ`, `jointAppendixCellsAt Φ` for every `principalPath` once Top's `hCor47`
  holds; its `hdual` conjunct is W1's `G34PhiWire.g34_phi1_of_chainC Φ`.

The bodies are the Leray bodies with every supplier replaced by its `…At Φ` counterpart; no
`…Leray` declaration at the Leray pin is read. At `Φ := prymFlatIsoLeray` the statements are the
Leray statements (checks module `TopOfOpenAtChecks.lean`).

Scope: claimed, these two statements for every flat `Φ`. Not claimed: the existence of chain C's
`gmFlatIso` (unit W3), any statement at `G34ActualPins.slitComparison`.
Assembly instrument: assumes the listed premises; it is not evidence that they hold.
-/

noncomputable section

open Filter Topology Set
open scoped TensorProduct UpperHalfPlane
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Program HodgeLean.Foundations.Program.G34Native

namespace HodgeLean.Papers.G34.G34ActualS2At

open G34RetainedMarkNonchoice (CellsReadsSlitForm)

local notation "Base" => (Fin 17 → ℂ)
local notation "Ambient" => (Fin 4 ⊕ Fin 4 → ℂ)
local notation "Period" => (Fin (4 ^ 2) → ℂ)
local notation "Block" => (Fin 4 → ℂ)
local notation "V" => (marked_smoothing_domain retainedSmoothingW : Set Base)
local notation "c" => (fun _ : Fin 17 ↦ markedRootPlumbingCenterOrder)
set_option hygiene false in
local notation "SlitAt" => G34ActualPinsGeo.pinTransfer G34PrymSlitDatum.prymSlitPin Φ
set_option hygiene false in
local notation "CurveAt" => G34PinCellsAt.curvePeriodMarksAt Φ
set_option hygiene false in
local notation "PAt" => G34PinCellsAt.jointAppendixCellsAt Φ
local notation "germ" => g34UnitGerm
local macro "flattenGraph" f:term:arg : term =>
  `(fun i : Fin (4 ^ 2) ↦
    let ij := finProdFinEquiv.symm (Fin.cast (sq 4) i)
    (LinearMap.toMatrix' ($f : Block →L[ℂ] Block).toLinearMap) ij.1 ij.2)
local macro "Mblock(" j:term ")" : term =>
  `(LinearMap.toContinuousLinearMap ((LinearMap.fst ℂ Block Block) ∘ₗ
    (marked_root_limit_chart true).toLinearMap ∘ₗ
      Matrix.toLin' (g34b_Mlog hp_embed 1 (fun _ : Fin 17 ↦ markedRootPlumbingCenterOrder) $j) ∘ₗ
    (marked_root_limit_chart true).symm.toLinearMap ∘ₗ LinearMap.inr ℂ Block Block))

variable {L' : d1_LocalSystem (boundary_punctured 17)}
  (Φ : L'.FlatIso (MarkedPhiPoweredTransportSplit.rootData G34PrymSlitDatum.prymSlitPin.data).variation.L)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **The Φ-block witness at `PinAt Φ`, with no hypotheses beyond `Φ`.** At a scale `q ≠ 0` with
`CellsReadsSlitForm (jointAppendixCellsAt Φ) q`, there are `limitPeriod`, `chart`, `ψ`, `columns`,
`e` meeting, jointly, the §2.2 plane equation (`VhsPlaneEq`), `hψ`, §2.3 (`hψ_compat_graph`), §2.4
(`hψ_compat_origin`), `hcolumns`, `hcolumns_zero`, §2.7 (`hcolumns_compat_motion`), §2.5
(`he_compat_chart`, for `period := jointPeriodScaledAt Φ hq hcells`) and §2.6 (`hderivative`), in
the texts of `AmendedTopBinders` at `PinAt Φ`, `curvePeriodMarksAt Φ`, `jointAppendixCellsAt Φ`.
The text and body of `G34ActualS2Leray.g34_actual_phiBlock_leray` with the suppliers at `Φ`: W1's
`g34_phi1_of_chainC Φ` (in place of `g34_actual_hdual_leray`), `g34_actual_hperiod_at Φ`,
`g34_hscale_unitGerm_at Φ`, `g34_actual_frame_conclusion_at Φ`, `g34_actual_S2_at Φ`,
`cellsReadsSlitForm_at Φ` and the joint period at `Φ`, `jointPeriodScaledAt_analytic Φ`,
`flatRetainedMark_at Φ`. Neither `hCor47` nor `principalPath` enters.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.2, Proposition 8.5
(`prop:boundary`, l.512–521, checked against source), read with §8.1 Lemma 8.1 first clause
(l.467–469, checked against source); `G34ActualS2Leray.g34_actual_phiBlock_leray` (text and
body), `G34PlaneTransversalActual.amended_vhs_conjunct`,
`G34PlaneCompletionActual.conjuncts_of_suppliers`, `.origin_of_continuous`,
`.limitPullback_finrank`, `G34PlaneChartTransitionActual.suppliers_S1_S3_of_transition`,
`g34_actual_S2_at`. -/
theorem g34_actual_phiBlock_at :
    ∃ (q : ℚ) (hq : q ≠ 0) (hcells : CellsReadsSlitForm PAt q)
      (limitPeriod : Base → Period)
      (chart : ((PAt).limitPullback →ₗ[ℂ] Ambient ⧸ (PAt).limitPullback) ≃ₗ[ℂ] Period)
      (ψ : Base → Period) (columns : Fin 17 → Base → Period) (e : Base → Period ≃ₗ[ℂ] Period),
      G34PlaneCompletionActual.VhsPlaneEq SlitAt CurveAt PAt germ
        (G34ActualReferenceAt.g34_hscale_unitGerm_at Φ) limitPeriod ∧
      AnalyticAt ℂ ψ 0 ∧
      (∀ u ∈ V ∩ (germ : Set Base),
        LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (ψ u))).prod LinearMap.id) =
          (LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (limitPeriod u))).prod LinearMap.id)).map
            (MarkedFullSlitMarking.printedUntwist 1 c u)) ∧
      ((LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (ψ 0))).prod LinearMap.id)).map
        (marked_root_limit_chart true).symm.toLinearMap = (PAt).limitPullback) ∧
      (∀ j, ContinuousAt (columns j) 0) ∧
      (∀ j, columns j 0 = chart (g34b_tangentMap (g34b_Mlog hp_embed 1 c)
        (PAt).limitPullback (Pi.single j 1))) ∧
      (∀ u ∈ V ∩ (germ : Set Base), ∀ j, columns j u = flattenGraph (Mblock(j))) ∧
      (∀ u ∈ V ∩ (germ : Set Base), ∀ v,
        e u (fderiv ℂ (G34JointPeriodAt.jointPeriodScaledAt Φ hq hcells) u v) =
          fderiv ℂ limitPeriod u v) ∧
      (∀ u ∈ V ∩ (germ : Set Base),
        LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (ψ u))).prod LinearMap.id) =
          (LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (limitPeriod u))).prod LinearMap.id)).map
            (MarkedFullSlitMarking.printedUntwist 1 c u) →
        ∀ j, fderiv ℂ limitPeriod u ((2 * Real.pi * Complex.I * u j) • Pi.single j 1) =
          flattenGraph (Mblock(j)) +
            (2 * Real.pi * Complex.I * u j) • fderiv ℂ ψ u (Pi.single j 1)) := by
  obtain ⟨q, hq, hcells⟩ := G34JointPeriodAt.cellsReadsSlitForm_at Φ
  have hWinding := G34ActualWinding.g34Winding_positive
  have hdual := G34PhiWire.g34_phi1_of_chainC Φ
  have hperiod := G34ActualReferenceAt.g34_actual_hperiod_at Φ
  obtain ⟨L, hL⟩ := G34PlaneTransversalActual.amended_vhs_conjunct SlitAt CurveAt PAt
    G34ActualWinding.g34Winding hWinding hdual hperiod
    (fun j _ ↦ G34ActualFrameAt.g34_actual_frame_conclusion_at Φ j)
    G34ActualPins.retainedSeed (G34JointPeriodAt.jointRetainedMarkScaledAt Φ hq)
    (G34JointPeriodAt.jointRetainedMarkScaledAt_polarization Φ hq hcells)
    (G34JointPeriodAt.jointPeriodScaledAt Φ hq hcells)
    (G34JointPeriodAt.jointPeriodScaledAt_mapsTo Φ hq hcells)
    (G34JointPeriodAt.jointPeriodScaledAt_filtration Φ hq hcells) germ
    (G34ActualReferenceAt.g34_hscale_unitGerm_at Φ)
  have hreturn := g34_retained_signed_actual_log SlitAt CurveAt PAt G34ActualWinding.g34Winding
    hWinding hdual hperiod (fun j _ ↦ G34ActualFrameAt.g34_actual_frame_conclusion_at Φ j)
  have hrank := G34PlaneCompletionActual.limitPullback_finrank SlitAt CurveAt PAt
    G34ActualWinding.g34Winding hWinding hdual hperiod
    (fun j _ ↦ G34ActualFrameAt.g34_actual_frame_conclusion_at Φ j)
  have han := G34JointPeriodAtAnalytic.jointPeriodScaledAt_analytic Φ hq hcells
  have hflat := fun u (_ : u ∈ V ∩ (germ : Set Base)) ↦
    G34PlaneChartTransitionFlat.flatReading_of_flatRetainedMark SlitAt CurveAt PAt
      G34ActualPins.retainedSeed (G34JointPeriodAt.jointRetainedMarkScaledAt Φ hq)
      (G34JointPeriodAt.jointPeriodScaledAt Φ hq hcells)
      (G34JointPeriodAt.jointPeriodScaledAt_filtration Φ hq hcells) germ
      (G34ActualReferenceAt.g34_hscale_unitGerm_at Φ) _
      (G34PlaneFlatSupply.eigenHalf_scaledReferenceMark _ hq _)
      (G34FlatRetainedMarkAt.flatRetainedMark_at Φ hq _ _) u
  have htr := G34PlaneChartTransitionFlat.localPlaneTransition_of_flatReading SlitAt CurveAt PAt
    G34ActualWinding.g34Winding hWinding hdual hperiod
    (fun j _ ↦ G34ActualFrameAt.g34_actual_frame_conclusion_at Φ j) G34ActualPins.retainedSeed
    (G34JointPeriodAt.jointPeriodScaledAt Φ hq hcells) germ
    (G34ActualReferenceAt.g34_hscale_unitGerm_at Φ) L hL hflat
  have hS13 := G34PlaneChartTransitionActual.suppliers_S1_S3_of_transition
    (G34JointPeriodAt.jointPeriodScaledAt Φ hq hcells) L _ han htr
  obtain ⟨chart, ψ, columns, e, hψ, hgraph, horigin, hcol, hcol0, hmotion, he, hderiv⟩ :=
    G34PlaneCompletionActual.conjuncts_of_suppliers SlitAt CurveAt PAt
      (G34JointPeriodAt.jointPeriodScaledAt Φ hq hcells) germ L
      ⟨hS13.1, g34_actual_S2_at Φ L hL, hS13.2⟩
      fun g hg hgL ↦ G34PlaneCompletionActual.origin_of_continuous SlitAt CurveAt PAt germ
        g34UnitGerm_zero (G34ActualReferenceAt.g34_hscale_unitGerm_at Φ) L hL
        (fun j ↦ ⟨2, (hreturn j).1⟩) hrank g hg hgL
  exact ⟨q, hq, hcells, L, chart, ψ, columns, e, hL, hψ, hgraph, horigin, hcol, hcol0, hmotion,
    he, hderiv⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **The Φ-block witness at `PinAt Φ` is chosen before `principalPath` and `hCor47`.** The
witness of `g34_actual_phiBlock_at Φ` satisfies `AmendedTopBinders` at `PinAt Φ`,
`curvePeriodMarksAt Φ`, `jointAppendixCellsAt Φ` (mark `jointRetainedMarkScaledAt Φ hq`, period
`jointPeriodScaledAt Φ hq hcells`) for every `principalPath` as soon as Top's binder `hCor47`
holds. Its `hdual` conjunct is W1's `G34PhiWire.g34_phi1_of_chainC Φ` (PHI-1 at `PinAt Φ`). The
text and body of `G34ActualS2Leray.g34_actual_amended_of_Cor47_uniform_leray` with the suppliers
at `Φ`, and the generic `flat_hperiod_compat_marking_of_hscale` at `g34_hscale_unitGerm_at Φ`;
`hCor47` enters only as its own conjunct.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.2, Proposition 8.5
(`prop:boundary`, l.512–521, checked against source), read with §8.1 Lemma 8.1 first clause
(l.467–469, checked against source); `G34ActualS2Leray.g34_actual_amended_of_Cor47_uniform_leray`
(text and body), `g34_actual_phiBlock_at`, `G34PhiWire.g34_phi1_of_chainC`,
`G34FlatPositiveMark.flat_hperiod_compat_marking_of_hscale`. -/
theorem g34_actual_amended_of_Cor47_uniform_at :
    ∃ (q : ℚ) (hq : q ≠ 0) (hcells : CellsReadsSlitForm PAt q)
      (limitPeriod : Base → Period)
      (chart : ((PAt).limitPullback →ₗ[ℂ] Ambient ⧸ (PAt).limitPullback) ≃ₗ[ℂ] Period)
      (ψ : Base → Period) (columns : Fin 17 → Base → Period) (e : Base → Period ≃ₗ[ℂ] Period),
      ∀ (principalPath : G34RetainedPeriodPin.PrincipalPaths SlitAt),
      (∀ u (hu : u ∈ V ∩ (g34UnitGerm : Set Base)),
        wtr_WeilAlg ((markedPrintedGeometricPrymFamily.toPrymFamily).fiber
          (retainedSmoothingSelector ⟨u, hu.1⟩))) →
      G34PlaneWitnessActual.AmendedTopBinders SlitAt CurveAt PAt G34ActualWinding.g34Winding
        G34ActualPins.retainedSeed (G34JointPeriodAt.jointRetainedMarkScaledAt Φ hq)
        (G34JointPeriodAt.jointPeriodScaledAt Φ hq hcells) limitPeriod
        (G34FlatPositiveMark.flatPositiveMark principalPath PAt)
        principalPath g34UnitGerm chart ψ columns e := by
  obtain ⟨q, hq, hcells, L, chart, ψ, columns, e, hL, hψ, hgraph, horigin, hcol, hcol0, hmotion,
    he, hderiv⟩ := g34_actual_phiBlock_at Φ
  refine ⟨q, hq, hcells, L, chart, ψ, columns, e, fun principalPath hCor47 ↦ ?_⟩
  exact ⟨G34ActualWinding.g34Winding_positive,
    G34PhiWire.g34_phi1_of_chainC Φ,
    G34ActualReferenceAt.g34_actual_hperiod_at Φ,
    fun j _ ↦ G34ActualFrameAt.g34_actual_frame_conclusion_at Φ j,
    G34JointPeriodAt.jointRetainedMarkScaledAt_quadratic Φ hq,
    G34JointPeriodAt.jointRetainedMarkScaledAt_polarization Φ hq hcells,
    G34JointPeriodAt.jointPeriodScaledAt_mapsTo Φ hq hcells,
    G34JointPeriodAt.jointPeriodScaledAt_filtration Φ hq hcells, g34UnitGerm_zero, hCor47,
    G34JointPeriodAtAnalytic.jointPeriodScaledAt_analytic Φ hq hcells, hψ,
    (G34ActualReferenceAt.g34_hscale_unitGerm_at Φ),
    G34FlatPositiveMark.flat_hperiod_compat_marking_of_hscale principalPath _ g34UnitGerm
      (G34ActualReferenceAt.g34_hscale_unitGerm_at Φ),
    fun u hu hb _ ↦ hL u hu hb, hgraph, horigin, hcol, hcol0, hmotion, he, hderiv⟩

end HodgeLean.Papers.G34.G34ActualS2At

#print axioms HodgeLean.Papers.G34.G34ActualS2At.g34_actual_phiBlock_at
#print axioms HodgeLean.Papers.G34.G34ActualS2At.g34_actual_amended_of_Cor47_uniform_at
