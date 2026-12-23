module

public import HodgeLean.Foundations.Program.G34Native.Assembly.ActualS2Bridge
public import HodgeLean.Foundations.Program.G34Native.Assembly.ActualSlitFrameOrigin
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryFrameGraphChart

/-! # S2 at Top's actual pins, and the Φ-block witness without `hCor47`

* `g34_actual_S2`: the `hS2` hypothesis of `G34PlaneFlatSupply.amended_completion_actual_of_S2`,
  with no hypotheses: the bridge `G34ActualS2Bridge.g34_actual_S2_of_units` applied to
  `g34_s2_frame_origin_eq_limit` and `paperGraph_coord_analytic_of_frames`.
* `g34_amended_rank_actual_of_Cor47`: amended binders and full rank at the actual pins, with
  hypotheses `principalPath` and `hCor47` only.
* `g34_actual_phiBlock`: one joint witness `limitPeriod`, `chart`, `ψ`, `columns`, `e` (at a scale
  `q` with `CellsReadsSlitForm jointAppendixCells q`) for every Φ-block conjunct of
  `AmendedTopBinders` at the actual pins, with **no hypotheses**. The body follows
  `G34PlaneCompletionActual.amended_completion_of_suppliers` and the flat-mark chain of
  `G34PlaneFlatSupply.amended_completion_actual_of_S2_of_cells`: in those bodies `hCor47` is only
  passed through as its own conjunct, and no witness is built from it. The §2.2 conjunct is
  stated as `VhsPlaneEq` (its form without the `hperiod_compat_marking` premise), which does not
  mention `principalPath`.
* `g34_actual_amended_of_Cor47_uniform`: the same witness, chosen before `principalPath` and
  `hCor47`, satisfies `AmendedTopBinders` for every `principalPath` once `hCor47` holds.
* One projection per Φ-block conjunct (`g34_actual_phi_*`), each with exactly the hypotheses its
  text needs: none, except `g34_actual_phi_hperiod_compat_vhs`, whose text mentions `principalPath`
  (through `referenceComparison` and `flatPositiveMark`). Assembly instrument: assumes the listed
  premises; it is not evidence that they hold. -/

@[expose] public section

noncomputable section

open Filter Topology Set
open scoped TensorProduct UpperHalfPlane
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters

namespace HodgeLean.Foundations.Program.G34Native.G34ActualS2

open G34RetainedMarkNonchoice

local notation "Base" => (Fin 17 → ℂ)
local notation "Ambient" => (Fin 4 ⊕ Fin 4 → ℂ)
local notation "Period" => (Fin (4 ^ 2) → ℂ)
local notation "Block" => (Fin 4 → ℂ)
local notation "V" => (marked_smoothing_domain retainedSmoothingW : Set Base)
local notation "SlitD" => MarkedPhiPoweredTransportSplit.rootData G34ActualPins.slitComparison.data
local notation "root" => hp_embed QuadraticAlgebra.omega
set_option quotPrecheck false in
local notation "E" => (marked_diagonal_operator SlitD).eigenspace root
local notation "c" => (fun _ : Fin 17 ↦ markedRootPlumbingCenterOrder)
local notation "P" => G34ActualJointMark.jointAppendixCells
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

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **S2 at Top's actual pins.** For every `limitPeriod` meeting the §2.2 plane
equation `VhsPlaneEq` at the actual pins and the unit germ, `limitPeriod − K_u` agrees near `0` on
`V ∩ germ` with a function analytic at `0`. No hypotheses: the bridge `g34_actual_S2_of_units`
applied to U5a (`g34_s2_frame_origin_eq_limit`) and U5b (`paperGraph_coord_analytic_of_frames`, at
`F := Fin 17 → ℂ`). Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.2, Proposition 8.5 (citation not
checked against the text); `G34ActualS2Bridge.g34_actual_S2_of_units`,
`g34_s2_frame_origin_eq_limit`, `HodgeLean.Foundations.Program.paperGraph_coord_analytic_of_frames`.
-/
theorem g34_actual_S2 :
    ∀ limitPeriod : Base → Period,
      G34PlaneCompletionActual.VhsPlaneEq G34ActualPins.slitComparison
        G34ActualPins.curvePeriodMarks G34ActualJointMark.jointAppendixCells g34UnitGerm
        g34_hscale_unitGerm limitPeriod →
        ∃ g : Base → Period, AnalyticAt ℂ g 0 ∧
          (∀ᶠ u in 𝓝 0, u ∈ V ∩ (g34UnitGerm : Set Base) →
            g u = limitPeriod u - G34PlaneWitnessTop.ofMatL (G34PlaneCompletionActual.shearMat u)) :=
  G34ActualS2Bridge.g34_actual_S2_of_units
    (fun W hW h0 τ hτ hli hspan ↦ g34_s2_frame_origin_eq_limit W hW h0 τ hτ hli hspan)
    (fun w U hU x₀ hx₀ hw hli htr ↦
      HodgeLean.Foundations.Program.paperGraph_coord_analytic_of_frames w U hU x₀ hx₀ hw hli htr)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **Amended binders and full rank at the actual pins, S2 supplied.** Hypotheses `principalPath`
and Top's binder `hCor47` only: `g34_amended_rank_actual_of_S2` applied to
`g34_actual_S2`. This is also the contract check that `g34_actual_S2` is accepted as the `hS2`
binder of `amended_completion_actual_of_S2` (through `g34_amended_rank_actual_of_S2`).
Source: `G34TopAmendedBindersChecks.g34_amended_rank_actual_of_S2`, `g34_actual_S2`;
G34 v1.5, §8.2, Proposition 8.5 (citation not checked against the text). -/
theorem g34_amended_rank_actual_of_Cor47
    (principalPath : G34RetainedPeriodPin.PrincipalPaths G34ActualPins.slitComparison)
    (hCor47 : ∀ u (hu : u ∈ V ∩ (g34UnitGerm : Set Base)),
      wtr_WeilAlg ((markedPrintedGeometricPrymFamily.toPrymFamily).fiber
        (retainedSmoothingSelector ⟨u, hu.1⟩))) :
    ∃ (q : ℚ) (hq : q ≠ 0) (hcells : CellsReadsSlitForm G34ActualJointMark.jointAppendixCells q)
      (limitPeriod : Base → Period)
      (chart : (G34ActualJointMark.jointAppendixCells.limitPullback →ₗ[ℂ]
        Ambient ⧸ G34ActualJointMark.jointAppendixCells.limitPullback) ≃ₗ[ℂ] Period)
      (ψ : Base → Period) (columns : Fin 17 → Base → Period) (e : Base → Period ≃ₗ[ℂ] Period),
      G34PlaneWitnessActual.AmendedTopBinders G34ActualPins.slitComparison
        G34ActualPins.curvePeriodMarks G34ActualJointMark.jointAppendixCells
        G34ActualWinding.g34Winding G34ActualPins.retainedSeed (jointRetainedMarkScaled hq)
        (G34JointPeriodScaled.jointPeriodScaled hq hcells) limitPeriod
        (G34FlatPositiveMark.flatPositiveMark principalPath G34ActualJointMark.jointAppendixCells)
        principalPath g34UnitGerm chart ψ columns e ∧
      ∃ t ∈ V ∩ (g34UnitGerm : Set Base),
        Module.finrank ℂ (LinearMap.range
          (fderiv ℂ (G34JointPeriodScaled.jointPeriodScaled hq hcells) t : Base →ₗ[ℂ] Period)) =
          4 ^ 2 :=
  G34TopAmendedBindersChecks.g34_amended_rank_actual_of_S2 principalPath g34_actual_S2 hCor47

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **The Φ-block witness at the actual pins, with no hypotheses.** At a scale `q ≠ 0` with
`CellsReadsSlitForm jointAppendixCells q`, there are `limitPeriod`, `chart`, `ψ`, `columns`, `e`
meeting, jointly, the §2.2 plane equation (`VhsPlaneEq`), `hψ`, §2.3 (`hψ_compat_graph`), §2.4
(`hψ_compat_origin`), `hcolumns`, `hcolumns_zero`, §2.7 (`hcolumns_compat_motion`), §2.5
(`he_compat_chart`, for `period := jointPeriodScaled hq hcells`) and §2.6 (`hderivative`), in
the texts of `AmendedTopBinders`. Route: the body of
`G34PlaneCompletionActual.amended_completion_of_suppliers` at the actual pins, with the suppliers
of the flat-mark chain (`amended_completion_actual_of_S2_of_cells`: S1 and S3 from
`localPlaneTransition_of_flatReading`, `flatReading_of_flatRetainedMark`,
`eigenHalf_scaledReferenceMark`, `flatRetainedMark_actual`; S2 from `g34_actual_S2`). Neither
`hCor47` nor `principalPath` enters.
Source: `G34PlaneTransversalActual.amended_vhs_conjunct`,
`G34PlaneCompletionActual.conjuncts_of_suppliers`, `.origin_of_continuous`,
`.limitPullback_finrank`, `G34PlaneChartTransitionActual.suppliers_S1_S3_of_transition`,
`g34_actual_S2`; G34 v1.5, §8.2, Proposition 8.5 (citation not checked against the text). -/
theorem g34_actual_phiBlock :
    ∃ (q : ℚ) (hq : q ≠ 0) (hcells : CellsReadsSlitForm P q)
      (limitPeriod : Base → Period)
      (chart : ((P).limitPullback →ₗ[ℂ] Ambient ⧸ (P).limitPullback) ≃ₗ[ℂ] Period)
      (ψ : Base → Period) (columns : Fin 17 → Base → Period) (e : Base → Period ≃ₗ[ℂ] Period),
      G34PlaneCompletionActual.VhsPlaneEq G34ActualPins.slitComparison
        G34ActualPins.curvePeriodMarks P germ g34_hscale_unitGerm limitPeriod ∧
      AnalyticAt ℂ ψ 0 ∧
      (∀ u ∈ V ∩ (germ : Set Base),
        LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (ψ u))).prod LinearMap.id) =
          (LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (limitPeriod u))).prod LinearMap.id)).map
            (MarkedFullSlitMarking.printedUntwist 1 c u)) ∧
      ((LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (ψ 0))).prod LinearMap.id)).map
        (marked_root_limit_chart true).symm.toLinearMap = (P).limitPullback) ∧
      (∀ j, ContinuousAt (columns j) 0) ∧
      (∀ j, columns j 0 = chart (g34b_tangentMap (g34b_Mlog hp_embed 1 c)
        (P).limitPullback (Pi.single j 1))) ∧
      (∀ u ∈ V ∩ (germ : Set Base), ∀ j, columns j u = flattenGraph (Mblock(j))) ∧
      (∀ u ∈ V ∩ (germ : Set Base), ∀ v,
        e u (fderiv ℂ (G34JointPeriodScaled.jointPeriodScaled hq hcells) u v) =
          fderiv ℂ limitPeriod u v) ∧
      (∀ u ∈ V ∩ (germ : Set Base),
        LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (ψ u))).prod LinearMap.id) =
          (LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (limitPeriod u))).prod LinearMap.id)).map
            (MarkedFullSlitMarking.printedUntwist 1 c u) →
        ∀ j, fderiv ℂ limitPeriod u ((2 * Real.pi * Complex.I * u j) • Pi.single j 1) =
          flattenGraph (Mblock(j)) +
            (2 * Real.pi * Complex.I * u j) • fderiv ℂ ψ u (Pi.single j 1)) := by
  obtain ⟨q, hq, hcells⟩ := G34ActualCellsReadsSlitForm.jointAppendixCells_cellsReadsSlitForm
  have hWinding := G34ActualWinding.g34Winding_positive
  have hdual := G34PlaneWitnessActual.actual_hdual G34ActualPins.slitComparison rfl
  have hperiod := G34PlaneWitnessActual.actual_hperiod G34ActualPins.slitComparison
    G34ActualPins.curvePeriodMarks rfl HEq.rfl
  obtain ⟨L, hL⟩ := G34PlaneTransversalActual.amended_vhs_conjunct G34ActualPins.slitComparison
    G34ActualPins.curvePeriodMarks P G34ActualWinding.g34Winding hWinding hdual hperiod
    (fun j _ ↦ G34PlaneWitnessActual.actual_frame_conclusion j)
    G34ActualPins.retainedSeed (jointRetainedMarkScaled hq)
    (jointRetainedMarkScaled_polarization hq hcells)
    (G34JointPeriodScaled.jointPeriodScaled hq hcells)
    (G34JointPeriodScaled.jointPeriodScaled_mapsTo hq hcells)
    (G34JointPeriodScaled.jointPeriodScaled_filtration hq hcells) germ g34_hscale_unitGerm
  have hreturn := g34_retained_signed_actual_log G34ActualPins.slitComparison
    G34ActualPins.curvePeriodMarks P G34ActualWinding.g34Winding hWinding hdual hperiod
    (fun j _ ↦ G34PlaneWitnessActual.actual_frame_conclusion j)
  have hrank := G34PlaneCompletionActual.limitPullback_finrank G34ActualPins.slitComparison
    G34ActualPins.curvePeriodMarks P G34ActualWinding.g34Winding hWinding hdual hperiod
    (fun j _ ↦ G34PlaneWitnessActual.actual_frame_conclusion j)
  have han := G34JointPeriodAnalytic.jointPeriodScaled_analytic hq hcells
  have hflat := fun u (_ : u ∈ V ∩ (germ : Set Base)) ↦
    G34PlaneChartTransitionFlat.flatReading_of_flatRetainedMark G34ActualPins.slitComparison
      G34ActualPins.curvePeriodMarks P G34ActualPins.retainedSeed (jointRetainedMarkScaled hq)
      (G34JointPeriodScaled.jointPeriodScaled hq hcells)
      (G34JointPeriodScaled.jointPeriodScaled_filtration hq hcells) germ g34_hscale_unitGerm _
      (G34PlaneFlatSupply.eigenHalf_scaledReferenceMark _ hq _)
      (G34PlaneFlatSupply.flatRetainedMark_actual hq _ _) u
  have htr := G34PlaneChartTransitionFlat.localPlaneTransition_of_flatReading
    G34ActualPins.slitComparison G34ActualPins.curvePeriodMarks P G34ActualWinding.g34Winding
    hWinding hdual hperiod
    (fun j _ ↦ G34PlaneWitnessActual.actual_frame_conclusion j) G34ActualPins.retainedSeed
    (G34JointPeriodScaled.jointPeriodScaled hq hcells) germ g34_hscale_unitGerm L hL hflat
  have hS13 := G34PlaneChartTransitionActual.suppliers_S1_S3_of_transition
    (G34JointPeriodScaled.jointPeriodScaled hq hcells) L _ han htr
  obtain ⟨chart, ψ, columns, e, hψ, hgraph, horigin, hcol, hcol0, hmotion, he, hderiv⟩ :=
    G34PlaneCompletionActual.conjuncts_of_suppliers G34ActualPins.slitComparison
      G34ActualPins.curvePeriodMarks P (G34JointPeriodScaled.jointPeriodScaled hq hcells) germ L
      ⟨hS13.1, g34_actual_S2 L hL, hS13.2⟩
      fun g hg hgL ↦ G34PlaneCompletionActual.origin_of_continuous G34ActualPins.slitComparison
        G34ActualPins.curvePeriodMarks P germ g34UnitGerm_zero g34_hscale_unitGerm L hL
        (fun j ↦ ⟨2, (hreturn j).1⟩) hrank g hg hgL
  exact ⟨q, hq, hcells, L, chart, ψ, columns, e, hL, hψ, hgraph, horigin, hcol, hcol0, hmotion,
    he, hderiv⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **The Φ-block witness is chosen before `principalPath` and `hCor47`.** The witness of
`g34_actual_phiBlock` satisfies `AmendedTopBinders` at the actual pins for every `principalPath`
as soon as Top's binder `hCor47` holds. The remaining model-side conjuncts are the suppliers used
in `amended_completion_actual_of_S2_of_cells` (`jointRetainedMarkScaled_quadratic`,
`jointPeriodScaled_analytic`, `flat_hperiod_compat_marking`, `g34UnitGerm_zero`), and `hCor47`
enters only as its own conjunct.
Source: `g34_actual_phiBlock`, `G34PlaneFlatSupply.amended_completion_actual_of_S2_of_cells`;
G34 v1.5, §8.2, Proposition 8.5 (citation not checked against the text). -/
theorem g34_actual_amended_of_Cor47_uniform :
    ∃ (q : ℚ) (hq : q ≠ 0) (hcells : CellsReadsSlitForm P q)
      (limitPeriod : Base → Period)
      (chart : ((P).limitPullback →ₗ[ℂ] Ambient ⧸ (P).limitPullback) ≃ₗ[ℂ] Period)
      (ψ : Base → Period) (columns : Fin 17 → Base → Period) (e : Base → Period ≃ₗ[ℂ] Period),
      ∀ (principalPath : G34RetainedPeriodPin.PrincipalPaths G34ActualPins.slitComparison),
      (∀ u (hu : u ∈ V ∩ (g34UnitGerm : Set Base)),
        wtr_WeilAlg ((markedPrintedGeometricPrymFamily.toPrymFamily).fiber
          (retainedSmoothingSelector ⟨u, hu.1⟩))) →
      G34PlaneWitnessActual.AmendedTopBinders G34ActualPins.slitComparison
        G34ActualPins.curvePeriodMarks P G34ActualWinding.g34Winding G34ActualPins.retainedSeed
        (jointRetainedMarkScaled hq) (G34JointPeriodScaled.jointPeriodScaled hq hcells) limitPeriod
        (G34FlatPositiveMark.flatPositiveMark principalPath P)
        principalPath g34UnitGerm chart ψ columns e := by
  obtain ⟨q, hq, hcells, L, chart, ψ, columns, e, hL, hψ, hgraph, horigin, hcol, hcol0, hmotion,
    he, hderiv⟩ := g34_actual_phiBlock
  refine ⟨q, hq, hcells, L, chart, ψ, columns, e, fun principalPath hCor47 ↦ ?_⟩
  exact ⟨G34ActualWinding.g34Winding_positive,
    G34PlaneWitnessActual.actual_hdual _ rfl,
    G34PlaneWitnessActual.actual_hperiod _ _ rfl HEq.rfl,
    fun j _ ↦ G34PlaneWitnessActual.actual_frame_conclusion j,
    jointRetainedMarkScaled_quadratic hq, jointRetainedMarkScaled_polarization hq hcells,
    G34JointPeriodScaled.jointPeriodScaled_mapsTo hq hcells,
    G34JointPeriodScaled.jointPeriodScaled_filtration hq hcells, g34UnitGerm_zero, hCor47,
    G34JointPeriodAnalytic.jointPeriodScaled_analytic hq hcells, hψ, g34_hscale_unitGerm,
    G34FlatPositiveMark.flat_hperiod_compat_marking principalPath _,
    fun u hu hb _ ↦ hL u hu hb, hgraph, horigin, hcol, hcol0, hmotion, he, hderiv⟩

/-! ### Per-conjunct projections of the Φ-block witness

Each projection exhibits the witness of `g34_actual_phiBlock` for one conjunct of
`AmendedTopBinders` at the actual pins. Hypotheses: none, except for §2.2, whose text mentions
`principalPath`. The data conjuncts `limitPeriod`, `ψ`, `columns`, `e` are the witnesses
themselves (`g34_actual_phiBlock`). -/

/-- §2.2 projection (`hperiod_compat_vhs`), in the conjunct's own text at the actual pins, for
any `principalPath` (which the text mentions).
Source: `g34_actual_phiBlock` (the `VhsPlaneEq` conjunct). -/
theorem g34_actual_phi_hperiod_compat_vhs
    (principalPath : G34RetainedPeriodPin.PrincipalPaths G34ActualPins.slitComparison) :
    ∃ (q : ℚ) (_ : q ≠ 0) (_ : CellsReadsSlitForm P q) (limitPeriod : Base → Period),
      ∀ u (hu : u ∈ V ∩ (germ : Set Base)),
        let b : boundary_punctured 17 := ⟨_, g34_hscale_unitGerm u hu⟩
        ∀ (hb : ∀ j, 0 < (b.val j).re),
        (G34RetainedPeriodPin.referenceComparison principalPath b hb ∘ₗ
            (P).leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap ∘ₗ
            MarkedFullSlitMarking.printedUntwist 1 c u =
          G34RetainedPeriodPin.printedInclusion (G34FlatPositiveMark.flatPositiveMark principalPath P)
            (MarkedFullSlitMarking.chartPoint SlitD b hb)) →
        ((LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (limitPeriod u))).prod LinearMap.id)).map
            (MarkedFullSlitMarking.printedUntwist 1 c u)).map
          ((P).leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap) =
        boundary_untwisted (SlitD).variation (fun _ ↦ (SlitD).reference)
          (boundary_principalLift ⟨_, g34_hscale_unitGerm u hu⟩) 1 ⊓ E := by
  obtain ⟨q, hq, hcells, L, -, -, -, -, hL, -⟩ := g34_actual_phiBlock
  exact ⟨q, hq, hcells, L, fun u hu hb _ ↦ hL u hu hb⟩

/-- `hψ` projection: the witness `ψ` is analytic at `0`. No hypotheses.
Source: `g34_actual_phiBlock`. -/
theorem g34_actual_phi_hψ :
    ∃ (q : ℚ) (_ : q ≠ 0) (_ : CellsReadsSlitForm P q) (_ : Base → Period) (ψ : Base → Period),
      AnalyticAt ℂ ψ 0 := by
  obtain ⟨q, hq, hcells, L, -, ψ, -, -, -, hψ, -⟩ := g34_actual_phiBlock
  exact ⟨q, hq, hcells, L, ψ, hψ⟩

/-- §2.3 projection (`hψ_compat_graph`). No hypotheses.
Source: `g34_actual_phiBlock`. -/
theorem g34_actual_phi_hψ_compat_graph :
    ∃ (q : ℚ) (_ : q ≠ 0) (_ : CellsReadsSlitForm P q) (limitPeriod ψ : Base → Period),
      ∀ u ∈ V ∩ (germ : Set Base),
        LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (ψ u))).prod LinearMap.id) =
          (LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (limitPeriod u))).prod LinearMap.id)).map
            (MarkedFullSlitMarking.printedUntwist 1 c u) := by
  obtain ⟨q, hq, hcells, L, -, ψ, -, -, -, -, hgraph, -⟩ := g34_actual_phiBlock
  exact ⟨q, hq, hcells, L, ψ, hgraph⟩

/-- §2.4 projection (`hψ_compat_origin`). No hypotheses.
Source: `g34_actual_phiBlock`. -/
theorem g34_actual_phi_hψ_compat_origin :
    ∃ (q : ℚ) (_ : q ≠ 0) (_ : CellsReadsSlitForm P q) (_ : Base → Period) (ψ : Base → Period),
      (LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (ψ 0))).prod LinearMap.id)).map
        (marked_root_limit_chart true).symm.toLinearMap = (P).limitPullback := by
  obtain ⟨q, hq, hcells, L, -, ψ, -, -, -, -, -, horigin, -⟩ := g34_actual_phiBlock
  exact ⟨q, hq, hcells, L, ψ, horigin⟩

/-- `hcolumns` projection. No hypotheses.
Source: `g34_actual_phiBlock`. -/
theorem g34_actual_phi_hcolumns :
    ∃ (q : ℚ) (_ : q ≠ 0) (_ : CellsReadsSlitForm P q) (columns : Fin 17 → Base → Period),
      ∀ j, ContinuousAt (columns j) 0 := by
  obtain ⟨q, hq, hcells, -, -, -, columns, -, -, -, -, -, hcol, -⟩ := g34_actual_phiBlock
  exact ⟨q, hq, hcells, columns, hcol⟩

/-- `hcolumns_zero` projection. No hypotheses.
Source: `g34_actual_phiBlock`. -/
theorem g34_actual_phi_hcolumns_zero :
    ∃ (q : ℚ) (_ : q ≠ 0) (_ : CellsReadsSlitForm P q)
      (chart : ((P).limitPullback →ₗ[ℂ] Ambient ⧸ (P).limitPullback) ≃ₗ[ℂ] Period)
      (columns : Fin 17 → Base → Period),
      ∀ j, columns j 0 = chart (g34b_tangentMap (g34b_Mlog hp_embed 1 c)
        (P).limitPullback (Pi.single j 1)) := by
  obtain ⟨q, hq, hcells, -, chart, -, columns, -, -, -, -, -, -, hcol0, -⟩ := g34_actual_phiBlock
  exact ⟨q, hq, hcells, chart, columns, hcol0⟩

/-- §2.7 projection (`hcolumns_compat_motion`). No hypotheses.
Source: `g34_actual_phiBlock`. -/
theorem g34_actual_phi_hcolumns_compat_motion :
    ∃ (q : ℚ) (_ : q ≠ 0) (_ : CellsReadsSlitForm P q) (columns : Fin 17 → Base → Period),
      ∀ u ∈ V ∩ (germ : Set Base), ∀ j, columns j u = flattenGraph (Mblock(j)) := by
  obtain ⟨q, hq, hcells, -, -, -, columns, -, -, -, -, -, -, -, hmotion, -⟩ := g34_actual_phiBlock
  exact ⟨q, hq, hcells, columns, hmotion⟩

/-- §2.5 projection (`he_compat_chart`), for `period := jointPeriodScaled hq hcells`. No
hypotheses.
Source: `g34_actual_phiBlock`. -/
theorem g34_actual_phi_he_compat_chart :
    ∃ (q : ℚ) (hq : q ≠ 0) (hcells : CellsReadsSlitForm P q) (limitPeriod : Base → Period)
      (e : Base → Period ≃ₗ[ℂ] Period),
      ∀ u ∈ V ∩ (germ : Set Base), ∀ v,
        e u (fderiv ℂ (G34JointPeriodScaled.jointPeriodScaled hq hcells) u v) =
          fderiv ℂ limitPeriod u v := by
  obtain ⟨q, hq, hcells, L, -, -, -, e, -, -, -, -, -, -, -, he, -⟩ := g34_actual_phiBlock
  exact ⟨q, hq, hcells, L, e, he⟩

/-- §2.6 projection (`hderivative`). No hypotheses.
Source: `g34_actual_phiBlock`. -/
theorem g34_actual_phi_hderivative :
    ∃ (q : ℚ) (_ : q ≠ 0) (_ : CellsReadsSlitForm P q) (limitPeriod ψ : Base → Period),
      ∀ u ∈ V ∩ (germ : Set Base),
        LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (ψ u))).prod LinearMap.id) =
          (LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (limitPeriod u))).prod LinearMap.id)).map
            (MarkedFullSlitMarking.printedUntwist 1 c u) →
        ∀ j, fderiv ℂ limitPeriod u ((2 * Real.pi * Complex.I * u j) • Pi.single j 1) =
          flattenGraph (Mblock(j)) +
            (2 * Real.pi * Complex.I * u j) • fderiv ℂ ψ u (Pi.single j 1) := by
  obtain ⟨q, hq, hcells, L, -, ψ, -, -, -, -, -, -, -, -, -, -, hderiv⟩ := g34_actual_phiBlock
  exact ⟨q, hq, hcells, L, ψ, hderiv⟩

end HodgeLean.Foundations.Program.G34Native.G34ActualS2

#print axioms HodgeLean.Foundations.Program.G34Native.G34ActualS2.g34_actual_S2
#print axioms HodgeLean.Foundations.Program.G34Native.G34ActualS2.g34_amended_rank_actual_of_Cor47
#print axioms HodgeLean.Foundations.Program.G34Native.G34ActualS2.g34_actual_phiBlock
#print axioms HodgeLean.Foundations.Program.G34Native.G34ActualS2.g34_actual_amended_of_Cor47_uniform
#print axioms HodgeLean.Foundations.Program.G34Native.G34ActualS2.g34_actual_phi_hperiod_compat_vhs
#print axioms HodgeLean.Foundations.Program.G34Native.G34ActualS2.g34_actual_phi_hψ
#print axioms HodgeLean.Foundations.Program.G34Native.G34ActualS2.g34_actual_phi_hψ_compat_graph
#print axioms HodgeLean.Foundations.Program.G34Native.G34ActualS2.g34_actual_phi_hψ_compat_origin
#print axioms HodgeLean.Foundations.Program.G34Native.G34ActualS2.g34_actual_phi_hcolumns
#print axioms HodgeLean.Foundations.Program.G34Native.G34ActualS2.g34_actual_phi_hcolumns_zero
#print axioms HodgeLean.Foundations.Program.G34Native.G34ActualS2.g34_actual_phi_hcolumns_compat_motion
#print axioms HodgeLean.Foundations.Program.G34Native.G34ActualS2.g34_actual_phi_he_compat_chart
#print axioms HodgeLean.Foundations.Program.G34Native.G34ActualS2.g34_actual_phi_hderivative
