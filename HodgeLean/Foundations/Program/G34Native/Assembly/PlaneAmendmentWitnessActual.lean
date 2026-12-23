module

public import HodgeLean.Foundations.Program.G34Native.Assembly.PeriodMap
public import HodgeLean.Foundations.Program.G34Native.Assembly.ActualPins
public import HodgeLean.Foundations.Program.G34Native.Assembly.ActualHdual
public import HodgeLean.Foundations.Program.G34Native.Assembly.ActualHperiod
public import HodgeLean.Foundations.Program.G34Native.Assembly.ActualJointMark
public import HodgeLean.Foundations.Program.G34Native.Assembly.ActualWinding
public import HodgeLean.Foundations.Program.G34Native.Assembly.GermScale
public import HodgeLean.Foundations.Program.G34Native.Assembly.PlaneAmendmentTransversalActual

/-! # The amended Φ binders at Top's own constants

This file states the binder set of `g34_retained_periodMap_rank` at Top's objects
(`AmendedTopBinders`, with the text check `amendedTopBinders_iff`), checks the frame and model
conjuncts jointly (`amendedTopBinders_frame_model_actual`), and shows that any witness yields an
analytic marked period of the actual retained Prym fibres with full rank
(`witness_actual_yields_immersion`). That is the period supply (Proposition 8.5's analytic and rank
content), not a contradiction; main has no supplier of it. The amended `hperiod_compat_vhs` conjunct
from Top's model-side binders is in `PlaneAmendmentTransversalActual`. Nothing imports this file;
`Top`, `TopSplit`, `PeriodMap` and every signature are unchanged. Assembly instrument: assumes the
listed premises; it is not evidence that they hold. -/

@[expose] public section

noncomputable section

open Filter Topology Set
open scoped BigOperators Matrix TensorProduct UpperHalfPlane
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Library.Hurwitz HodgeLean.Foundations.WeilHermitian

namespace HodgeLean.Foundations.Program.G34Native.G34PlaneWitnessActual

open MarkedReferencePrymEndpoint (boundaryAnchor index)
open MarkedReferenceMeridianGeometry (CompactLift atAnchor)

/-! ### Notations of `PeriodMap.lean` (the text of `g34_retained_periodMap_rank`) -/

local notation "Base" => (Fin 17 → ℂ)
local notation "Ambient" => (Fin 4 ⊕ Fin 4 → ℂ)
local notation "Period" => (Fin (4 ^ 2) → ℂ)
local notation "W" => retainedSmoothingW
local notation "V" => (marked_smoothing_domain W : Set Base)
set_option hygiene false in
local notation "D" => MarkedPhiPoweredTransportSplit.rootData slitPin.data
local notation "H" => MarkedFullBasePrymTransport.periods
  MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
  MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
  (printedCommonWindow_hasWalks MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
    MarkedCompactTotal.printed_fibre_monodromy_agreement_actual)
local notation "Cover" => MarkedCompactTotal.printedCommonWindowFamily
  MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
  MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "hCover" => MarkedActualPoweredBraid.actual_printed_configuration_covering
set_option hygiene false in
local notation "hr" => slitPin.radius_eq
set_option hygiene false in
local notation "href" => slitPin.anchor_eq
set_option quotPrecheck false in
local notation "loop(" j ")" => Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦ (D).reference) j)
set_option quotPrecheck false in
local notation "T(" j ")" => (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j).toLinearMap
local notation "root" => hp_embed QuadraticAlgebra.omega
set_option quotPrecheck false in
local notation "E" => (marked_diagonal_operator D).eigenspace root
local notation "c" => (fun _ : Fin 17 ↦ markedRootPlumbingCenterOrder)
local notation "M(" j ")" => g34b_Mlog hp_embed 1 c j
local notation "Braid" =>
  FundamentalGroup _ (marked_plumbing_configuration marked_plumbing_basepoint)

/-! ### Notations of `Top.lean` (the text of `g34_actual_theoremA_of_premises`) -/

local notation "SlitWindow" => retainedSmoothingW
local notation "Prym" => markedPrintedGeometricPrymFamily.toPrymFamily
local notation "SlitPatch" => (marked_smoothing_domain SlitWindow : Set Base)
set_option hygiene false in
local notation "SlitData" => MarkedPhiPoweredTransportSplit.rootData slitPin.data
local notation "SlitPeriods" => MarkedFullBasePrymTransport.periods
  MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
  MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
  (printedCommonWindow_hasWalks MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
    MarkedCompactTotal.printed_fibre_monodromy_agreement_actual)
set_option quotPrecheck false in
local notation "loopTop(" j ")" =>
  Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦ (SlitData).reference) j)
set_option quotPrecheck false in
local notation "SlitReturn(" j ")" =>
  (boundary_monodromy (SlitData).variation (fun _ ↦ (SlitData).reference) j).toLinearMap
set_option quotPrecheck false in
local notation "LeftEig" => (marked_diagonal_operator SlitData).eigenspace root
local notation "SlitPowers" => (fun _ : Fin 17 ↦ markedRootPlumbingCenterOrder)
local notation "SlitLog(" j ")" => g34b_Mlog hp_embed 1 SlitPowers j

local notation "Block" => (Fin 4 → ℂ)
local macro "flattenGraph" f:term:arg : term =>
  `(fun i : Fin (4 ^ 2) ↦
    let ij := finProdFinEquiv.symm (Fin.cast (sq 4) i)
    (LinearMap.toMatrix' ($f : Block →L[ℂ] Block).toLinearMap) ij.1 ij.2)
-- The `Mblock j` (§2 notation): the upper-right block
-- `fst ∘ chartL ∘ toLin' M(j) ∘ chartL⁻¹ ∘ inr` of the printed logarithm.
local macro "Mblock(" j:term ")" : term =>
  `(LinearMap.toContinuousLinearMap ((LinearMap.fst ℂ Block Block) ∘ₗ
    (marked_root_limit_chart true).toLinearMap ∘ₗ
      Matrix.toLin' (g34b_Mlog hp_embed 1 (fun _ : Fin 17 ↦ markedRootPlumbingCenterOrder) $j) ∘ₗ
    (marked_root_limit_chart true).symm.toLinearMap ∘ₗ LinearMap.inr ℂ Block Block))

section Pins

variable (slitPin : G34SlitComparisonPin) (curvePin : G34CurvePeriodMarkPin slitPin)
  (appendixPin : G34PhiAppendixCellPin slitPin curvePin)

set_option maxHeartbeats 400000 in
/-- The amended binder set of `g34_retained_periodMap_rank` (`PeriodMap.lean:1091`) at Top's own
constants. The pins `slitPin`, `curvePin`, `appendixPin` are Top's pin binders, and every object
derived from them (`appendixPin.leftEmbed`, `.limitPullback`, `.marking`, the slit datum `D`, its
monodromy `T(j)`, radius and untwisted planes, `g34_phi_actual_reference_dual`,
`curvePin.mark`) is Top's definition, not a free field. The arguments are exactly Top's bound
data: `winding`, `seed`, `mark`, `period`, the new `limitPeriod`, `positiveMark`,
`principalPath`, `germ`, `chart`, `ψ`, `columns`, `e`. The proof binder `hscale` is an inner `∃`
because later conjuncts mention it. Conjuncts in signature order; `hperiod_compat_vhs`,
`hψ_compat_graph`, `hψ_compat_origin`, `hcolumns_compat_motion`, `he_compat_chart` and
`hderivative` are the AFTER texts of amendment §2.2–2.7, every other conjunct is the text of
`PeriodMap.lean:1094-1152`, except `hCor47`, which is not a binder of `g34_retained_periodMap_rank`:
it is Top's binder 29 (`Top.lean:366-367`, between `hgerm` and `han`), included here in Top's
position so that the conjuncts cover Top's Φ binder block.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.2, Proposition 8.5 and
l.494, l.501, l.509, l.517 (checked against source). -/
def AmendedTopBinders
    (winding : Braid →* Multiplicative (Fin 17 → ℚ))
    (seed : wtr_Domain 4) (mark : G34RetainedPeriodPin.Marking seed)
    (period : Base → Period) (limitPeriod : Base → Period)
    (positiveMark : G34RetainedPeriodPin.PositiveMarking)
    (principalPath : G34RetainedPeriodPin.PrincipalPaths slitPin)
    (germ : TopologicalSpace.Opens Base)
    (chart : (appendixPin.limitPullback →ₗ[ℂ] Ambient ⧸ appendixPin.limitPullback) ≃ₗ[ℂ] Period)
    (ψ : Base → Period) (columns : Fin 17 → Base → Period)
    (e : Base → Period ≃ₗ[ℂ] Period) : Prop :=
  -- hWinding
  (∀ j : Fin 17, winding (markedPhiPositiveBraid j) = Multiplicative.ofAdd (Pi.single j 1)) ∧
  -- hdual
  (∀ j x, (g34_phi_actual_reference_dual slitPin) (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j x) =
      (b2b_dualLocalSystem H).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j)))) ((g34_phi_actual_reference_dual slitPin) x)) ∧
  -- hperiod
  (∀ (j : Fin 17) (lift : CompactLift Cover hCover j) l,
      curvePin.mark
        (atAnchor D hr href lift).val (atAnchor D hr href lift).property ((g34_phi_actual_reference_lattice_mark slitPin) l) =
      (g34_phi_actual_reference_lattice_mark slitPin) (((H).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j))))).symm l)) ∧
  -- hframe_compat_scalarExtension
  (∀ j,
      (∀ x, appendixPin.marking (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j x) =
        appendixPin.marking x + ((-(markedRootPlumbingCenterOrder : ℤ) : ℤ) : ParabolicK) •
          Matrix.toLin' (g34b_N j) (appendixPin.marking x)) →
      (T(j)).baseChange ℂ ∘ₗ appendixPin.leftEmbed = appendixPin.leftEmbed ∘ₗ (1 - Matrix.toLin' M(j))) ∧
  -- hJ
  G34RetainedPeriodPin.RespectsQuadraticAction mark ∧
  -- hpol
  G34RetainedPeriodPin.RespectsPolarization mark ∧
  -- mapsTo
  MapsTo period V (wtr_Domain 4 : Set Period) ∧
  -- filtration_eq
  G34RetainedPeriodPin.RespectsFiltration mark period ∧
  -- hgerm
  (0 : Base) ∈ germ ∧
  -- hCor47 (Top.lean:366)
  (∀ u (hu : u ∈ V ∩ (germ : Set Base)),
      wtr_WeilAlg ((markedPrintedGeometricPrymFamily.toPrymFamily).fiber
        (retainedSmoothingSelector ⟨u, hu.1⟩))) ∧
  -- han
  AnalyticOnNhd ℂ period (V ∩ (germ : Set Base)) ∧
  -- hψ
  AnalyticAt ℂ ψ 0 ∧
  -- hscale
  ∃ hscale : ∀ u ∈ V ∩ (germ : Set Base), (fun j ↦ u j / ((D).radius : ℂ)) ∈ boundary_punctured 17,
  -- hperiod_compat_marking
  (∀ u (hu : u ∈ V ∩ (germ : Set Base)),
      let b : boundary_punctured 17 := ⟨_, hscale u hu⟩
      ∀ (hb : ∀ j, 0 < (b.val j).re),
      G34RetainedPeriodPin.referenceComparison principalPath b hb ∘ₗ
          appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap ∘ₗ
          MarkedFullSlitMarking.printedUntwist 1 c u =
        G34RetainedPeriodPin.printedInclusion positiveMark
          (MarkedFullSlitMarking.chartPoint D b hb)) ∧
  -- hperiod_compat_vhs (AFTER, §2.2)
  (∀ u (hu : u ∈ V ∩ (germ : Set Base)),
      let b : boundary_punctured 17 := ⟨_, hscale u hu⟩
      ∀ (hb : ∀ j, 0 < (b.val j).re),
      (G34RetainedPeriodPin.referenceComparison principalPath b hb ∘ₗ
          appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap ∘ₗ
          MarkedFullSlitMarking.printedUntwist 1 c u =
        G34RetainedPeriodPin.printedInclusion positiveMark
          (MarkedFullSlitMarking.chartPoint D b hb)) →
      ((LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (limitPeriod u))).prod LinearMap.id)).map
          (MarkedFullSlitMarking.printedUntwist 1 c u)).map
        (appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap) =
      boundary_untwisted (D).variation (fun _ ↦ (D).reference)
        (boundary_principalLift ⟨_, hscale u hu⟩) 1 ⊓ E) ∧
  -- hψ_compat_graph (AFTER, §2.3)
  (∀ u ∈ V ∩ (germ : Set Base),
      LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (ψ u))).prod LinearMap.id) =
        (LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (limitPeriod u))).prod LinearMap.id)).map
          (MarkedFullSlitMarking.printedUntwist 1 c u)) ∧
  -- hψ_compat_origin (AFTER, §2.4)
  ((LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (ψ 0))).prod LinearMap.id)).map
      (marked_root_limit_chart true).symm.toLinearMap = appendixPin.limitPullback) ∧
  -- hcolumns
  (∀ j, ContinuousAt (columns j) 0) ∧
  -- hcolumns_zero
  (∀ j, columns j 0 = chart (g34b_tangentMap (g34b_Mlog hp_embed 1 c) appendixPin.limitPullback (Pi.single j 1))) ∧
  -- hcolumns_compat_motion (AFTER, §2.7)
  (∀ u ∈ V ∩ (germ : Set Base), ∀ j,
      columns j u = flattenGraph (Mblock(j))) ∧
  -- he_compat_chart (AFTER, §2.5)
  (∀ u ∈ V ∩ (germ : Set Base), ∀ v,
      e u (fderiv ℂ period u v) = fderiv ℂ limitPeriod u v) ∧
  -- hderivative (AFTER, §2.6)
  (∀ u ∈ V ∩ (germ : Set Base),
      LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (ψ u))).prod LinearMap.id) =
        (LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (limitPeriod u))).prod LinearMap.id)).map
          (MarkedFullSlitMarking.printedUntwist 1 c u) →
      ∀ j, fderiv ℂ limitPeriod u ((2 * Real.pi * Complex.I * u j) • Pi.single j 1) =
        flattenGraph (Mblock(j)) + (2 * Real.pi * Complex.I * u j) • fderiv ℂ ψ u (Pi.single j 1))

set_option maxHeartbeats 400000 in
/-- The text check: `AmendedTopBinders` equals, by `Iff.rfl`, a copy of the amended binder block
written in `Top.lean`'s own notation (`SlitPatch`, `SlitData`, `SlitPeriods`, `SlitReturn`,
`SlitLog`, `LeftEig`, `SlitPowers`, `Prym`; `Top.lean:340-416` with the AFTER texts of amendment
§2.2–2.7). `hCor47` (`Top.lean:366-367`) is covered, in Top's position between `hgerm` and `han`.
The comparison is against this copy, typed by hand in Top's notation; it is not a mechanical
comparison with `Top.lean`. What `Iff.rfl` does check is that the two
notation sets elaborate to the same constants.
Source: `Top.lean:340-416` (`g34_actual_theoremA_of_premises`). -/
theorem amendedTopBinders_iff
    (winding : Braid →* Multiplicative (Fin 17 → ℚ))
    (seed : wtr_Domain 4) (retainedMark : G34RetainedPeriodPin.Marking seed)
    (period : Base → Period) (limitPeriod : Base → Period)
    (positiveMark : G34RetainedPeriodPin.PositiveMarking)
    (principalPath : G34RetainedPeriodPin.PrincipalPaths slitPin)
    (germ : TopologicalSpace.Opens Base)
    (chart : (appendixPin.limitPullback →ₗ[ℂ] Ambient ⧸ appendixPin.limitPullback) ≃ₗ[ℂ] Period)
    (ψ : Base → Period) (columns : Fin 17 → Base → Period)
    (e : Base → Period ≃ₗ[ℂ] Period) :
    AmendedTopBinders slitPin curvePin appendixPin winding seed retainedMark period limitPeriod
        positiveMark principalPath germ chart ψ columns e ↔
      (∀ j : Fin 17, winding (markedPhiPositiveBraid j) = Multiplicative.ofAdd (Pi.single j 1)) ∧
      (∀ j x, (g34_phi_actual_reference_dual slitPin) (boundary_monodromy (SlitData).variation (fun _ ↦ (SlitData).reference) j x) =
        (b2b_dualLocalSystem SlitPeriods).transport (FundamentalGroup.toPath
          (FundamentalGroup.fromPath (loopTop(j)))) ((g34_phi_actual_reference_dual slitPin) x)) ∧
      (∀ (j : Fin 17) (lift : CompactLift Cover hCover j) l,
        curvePin.mark
          (atAnchor SlitData hr href lift).val (atAnchor SlitData hr href lift).property ((g34_phi_actual_reference_lattice_mark slitPin) l) =
        (g34_phi_actual_reference_lattice_mark slitPin) (((SlitPeriods).transport (FundamentalGroup.toPath
          (FundamentalGroup.fromPath (loopTop(j))))).symm l)) ∧
      (∀ j,
        (∀ x, appendixPin.marking (boundary_monodromy (SlitData).variation (fun _ ↦ (SlitData).reference) j x) =
          appendixPin.marking x + ((-(markedRootPlumbingCenterOrder : ℤ) : ℤ) : ParabolicK) •
            Matrix.toLin' (g34b_N j) (appendixPin.marking x)) →
        (SlitReturn(j)).baseChange ℂ ∘ₗ appendixPin.leftEmbed = appendixPin.leftEmbed ∘ₗ (1 - Matrix.toLin' SlitLog(j))) ∧
      G34RetainedPeriodPin.RespectsQuadraticAction retainedMark ∧
      G34RetainedPeriodPin.RespectsPolarization retainedMark ∧
      MapsTo period SlitPatch (wtr_Domain 4 : Set Period) ∧
      G34RetainedPeriodPin.RespectsFiltration retainedMark period ∧
      (0 : Base) ∈ germ ∧
      (∀ u (hu : u ∈ SlitPatch ∩ (germ : Set Base)),
        wtr_WeilAlg ((Prym).fiber (retainedSmoothingSelector ⟨u, hu.1⟩))) ∧
      AnalyticOnNhd ℂ period (SlitPatch ∩ (germ : Set Base)) ∧
      AnalyticAt ℂ ψ 0 ∧
      ∃ hscale : ∀ u ∈ SlitPatch ∩ (germ : Set Base), (fun j ↦ u j / ((SlitData).radius : ℂ)) ∈ boundary_punctured 17,
      (∀ u (hu : u ∈ SlitPatch ∩ (germ : Set Base)),
        let b : boundary_punctured 17 := ⟨_, hscale u hu⟩
        ∀ (hb : ∀ j, 0 < (b.val j).re),
        G34RetainedPeriodPin.referenceComparison principalPath b hb ∘ₗ
            appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap ∘ₗ
            MarkedFullSlitMarking.printedUntwist 1 SlitPowers u =
          G34RetainedPeriodPin.printedInclusion positiveMark
            (MarkedFullSlitMarking.chartPoint SlitData b hb)) ∧
      (∀ u (hu : u ∈ SlitPatch ∩ (germ : Set Base)),
        let b : boundary_punctured 17 := ⟨_, hscale u hu⟩
        ∀ (hb : ∀ j, 0 < (b.val j).re),
        (G34RetainedPeriodPin.referenceComparison principalPath b hb ∘ₗ
            appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap ∘ₗ
            MarkedFullSlitMarking.printedUntwist 1 SlitPowers u =
          G34RetainedPeriodPin.printedInclusion positiveMark
            (MarkedFullSlitMarking.chartPoint SlitData b hb)) →
        ((LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (limitPeriod u))).prod LinearMap.id)).map
            (MarkedFullSlitMarking.printedUntwist 1 SlitPowers u)).map
          (appendixPin.leftEmbed ∘ₗ (marked_root_limit_chart true).symm.toLinearMap) =
        boundary_untwisted (SlitData).variation (fun _ ↦ (SlitData).reference)
          (boundary_principalLift ⟨_, hscale u hu⟩) 1 ⊓ LeftEig) ∧
      (∀ u ∈ SlitPatch ∩ (germ : Set Base),
        LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (ψ u))).prod LinearMap.id) =
          (LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (limitPeriod u))).prod LinearMap.id)).map
            (MarkedFullSlitMarking.printedUntwist 1 SlitPowers u)) ∧
      ((LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (ψ 0))).prod LinearMap.id)).map
        (marked_root_limit_chart true).symm.toLinearMap = appendixPin.limitPullback) ∧
      (∀ j, ContinuousAt (columns j) 0) ∧
      (∀ j, columns j 0 = chart (g34b_tangentMap (g34b_Mlog hp_embed 1 SlitPowers) appendixPin.limitPullback (Pi.single j 1))) ∧
      (∀ u ∈ SlitPatch ∩ (germ : Set Base), ∀ j,
        columns j u = flattenGraph (Mblock(j))) ∧
      (∀ u ∈ SlitPatch ∩ (germ : Set Base), ∀ v,
        e u (fderiv ℂ period u v) = fderiv ℂ limitPeriod u v) ∧
      (∀ u ∈ SlitPatch ∩ (germ : Set Base),
        LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (ψ u))).prod LinearMap.id) =
          (LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (limitPeriod u))).prod LinearMap.id)).map
            (MarkedFullSlitMarking.printedUntwist 1 SlitPowers u) →
        ∀ j, fderiv ℂ limitPeriod u ((2 * Real.pi * Complex.I * u j) • Pi.single j 1) =
          flattenGraph (Mblock(j)) + (2 * Real.pi * Complex.I * u j) • fderiv ℂ ψ u (Pi.single j 1)) :=
  Iff.rfl

end Pins

/-! ### The frame and model conjuncts at the chosen pins

Each conjunct is stated at Top's pin binders and specialised by equations
`slitPin = G34ActualPins.slitComparison`, `curvePin = G34ActualPins.curvePeriodMarks` and
`appendixPin = G34ActualJointMark.jointAppendixCells`, so that the statements keep Top's text. -/

section ActualPins

variable (slitPin : G34SlitComparisonPin) (curvePin : G34CurvePeriodMarkPin slitPin)
  (appendixPin : G34PhiAppendixCellPin slitPin curvePin)

set_option maxHeartbeats 400000 in
/-- `hdual` (Top's text) at the chosen slit pin.
Source: `g34_phi_actual_hdual`. -/
theorem actual_hdual (hs : slitPin = G34ActualPins.slitComparison) :
    ∀ j x, (g34_phi_actual_reference_dual slitPin) (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j x) =
      (b2b_dualLocalSystem H).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j)))) ((g34_phi_actual_reference_dual slitPin) x) := by
  subst hs
  exact g34_phi_actual_hdual

set_option maxHeartbeats 400000 in
/-- `hperiod` (Top's text, at `curvePin.mark`, `atAnchor` and `H`) at the chosen slit and curve
pins.
Source: `g34_phi_actual_hperiod`. -/
theorem actual_hperiod (hs : slitPin = G34ActualPins.slitComparison)
    (hc : HEq curvePin G34ActualPins.curvePeriodMarks) :
    ∀ (j : Fin 17) (lift : CompactLift Cover hCover j) l,
      curvePin.mark
        (atAnchor D hr href lift).val (atAnchor D hr href lift).property ((g34_phi_actual_reference_lattice_mark slitPin) l) =
      (g34_phi_actual_reference_lattice_mark slitPin) (((H).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (loop(j))))).symm l) := by
  subst hs
  cases hc
  exact g34_phi_actual_hperiod

set_option maxHeartbeats 400000 in
/-- The antecedent of `hframe_compat_scalarExtension`, derived (not assumed) from `hWinding`,
`hdual` and `hperiod` at any appendix pin.
Source: `g34_phi_reference_rational_return`, `G34ActualWinding.g34Winding_positive`,
`actual_hdual`, `actual_hperiod`. -/
theorem actual_frame_antecedent (hs : slitPin = G34ActualPins.slitComparison)
    (hc : HEq curvePin G34ActualPins.curvePeriodMarks) :
    ∀ j x, appendixPin.marking (boundary_monodromy (D).variation (fun _ ↦ (D).reference) j x) =
      appendixPin.marking x + ((-(markedRootPlumbingCenterOrder : ℤ) : ℤ) : ParabolicK) •
        Matrix.toLin' (g34b_N j) (appendixPin.marking x) :=
  g34_phi_reference_rational_return slitPin curvePin appendixPin G34ActualWinding.g34Winding
    G34ActualWinding.g34Winding_positive (actual_hdual slitPin hs)
    (actual_hperiod slitPin curvePin hs hc)

set_option maxHeartbeats 400000 in
/-- The conclusion of `hframe_compat_scalarExtension` at the appendix pin
`G34ActualJointMark.jointAppendixCells`, from its derived antecedent.
Source: `G34ActualJointMark.canonicalPin_frame_compat`, `actual_frame_antecedent`. -/
theorem actual_frame_conclusion :
    ∀ j, (boundary_monodromy
        (MarkedPhiPoweredTransportSplit.rootData G34ActualPins.slitComparison.data).variation
        (fun _ ↦ (MarkedPhiPoweredTransportSplit.rootData G34ActualPins.slitComparison.data).reference)
        j).toLinearMap.baseChange ℂ ∘ₗ G34ActualJointMark.jointAppendixCells.leftEmbed =
      G34ActualJointMark.jointAppendixCells.leftEmbed ∘ₗ (1 - Matrix.toLin' (g34b_Mlog hp_embed 1
        (fun _ : Fin 17 ↦ markedRootPlumbingCenterOrder) j)) := fun j ↦
  G34ActualJointMark.canonicalPin_frame_compat
    G34ActualAppendixPin.appendixCells j
    (actual_frame_antecedent G34ActualPins.slitComparison G34ActualPins.curvePeriodMarks
      G34ActualJointMark.jointAppendixCells rfl HEq.rfl j)

end ActualPins

set_option maxHeartbeats 400000 in
/-- The frame and model conjuncts of `AmendedTopBinders` that involve no `limitPeriod`, `ψ`,
`columns`, `e`, `chart` or germ (`hWinding`, `hdual`, `hperiod`, `hframe_compat_scalarExtension`
with its antecedent derived, `hJ`, `hpol`, `mapsTo`, `filtration_eq`) hold together for
`winding := g34Winding`, `mark := retainedMarking`, `period := retainedPeriod`. Each is Top's text:
`hJ` at `RespectsQuadraticAction`, `hpol` at `polarizationVec`, `filtration_eq` at `weil_period_F`
and `b60c_F` of the actual fibres. Source: `actual_hdual`, `actual_hperiod`,
`actual_frame_antecedent`, `actual_frame_conclusion`, `G34ActualPins.retainedMarking_quadratic`,
`.retainedMarking_polarization`, `.retainedPeriod_mapsTo`, `.retainedPeriod_filtration`. -/
theorem amendedTopBinders_frame_model_actual :
    (∀ j : Fin 17, G34ActualWinding.g34Winding (markedPhiPositiveBraid j) =
        Multiplicative.ofAdd (Pi.single j 1)) ∧
    G34RetainedPeriodPin.RespectsQuadraticAction G34ActualPins.retainedMarking ∧
    G34RetainedPeriodPin.RespectsPolarization G34ActualPins.retainedMarking ∧
    MapsTo G34ActualPins.retainedPeriod V (wtr_Domain 4 : Set Period) ∧
    G34RetainedPeriodPin.RespectsFiltration G34ActualPins.retainedMarking
      G34ActualPins.retainedPeriod :=
  ⟨G34ActualWinding.g34Winding_positive, G34ActualPins.retainedMarking_quadratic,
    G34ActualPins.retainedMarking_polarization, G34ActualPins.retainedPeriod_mapsTo,
    G34ActualPins.retainedPeriod_filtration⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- The `hperiod_compat_vhs` conjunct at the actual data (`slitComparison`, `curvePeriodMarks`,
`jointAppendixCells`), with the unit germ and its `hscale`: one function `limitPeriod` satisfies the
plane equation at every positive-slit point of `V ∩ g34UnitGerm`, in the stronger form without the
`hperiod_compat_marking` antecedent. Every hypothesis of `amended_vhs_conjunct` is supplied here.
Source: `G34PlaneTransversalActual.amended_vhs_conjunct`, `g34_phi_actual_hdual`,
`g34_phi_actual_hperiod`, `actual_frame_conclusion`, `G34ActualPins.retainedMarking_polarization`,
`.retainedPeriod_mapsTo`, `.retainedPeriod_filtration`, `g34_hscale_unitGerm`. -/
theorem amended_vhs_conjunct_actual :
    ∃ limitPeriod : Base → Period, ∀ u (hu : u ∈ V ∩ (g34UnitGerm : Set Base)),
      ∀ (_ : ∀ j, 0 < ((⟨_, g34_hscale_unitGerm u hu⟩ : boundary_punctured 17).val j).re),
      ((LinearMap.range ((Matrix.toLin' (wtr_toMat 4 (limitPeriod u))).prod LinearMap.id)).map
          (MarkedFullSlitMarking.printedUntwist 1
            (fun _ : Fin 17 ↦ markedRootPlumbingCenterOrder) u)).map
        (G34ActualJointMark.jointAppendixCells.leftEmbed ∘ₗ
          (marked_root_limit_chart true).symm.toLinearMap) =
      boundary_untwisted
          (MarkedPhiPoweredTransportSplit.rootData G34ActualPins.slitComparison.data).variation
          (fun _ ↦ (MarkedPhiPoweredTransportSplit.rootData G34ActualPins.slitComparison.data).reference)
          (boundary_principalLift ⟨_, g34_hscale_unitGerm u hu⟩) 1 ⊓
        (marked_diagonal_operator
          (MarkedPhiPoweredTransportSplit.rootData G34ActualPins.slitComparison.data)).eigenspace
          (hp_embed QuadraticAlgebra.omega) :=
  G34PlaneTransversalActual.amended_vhs_conjunct G34ActualPins.slitComparison
    G34ActualPins.curvePeriodMarks G34ActualJointMark.jointAppendixCells
    G34ActualWinding.g34Winding G34ActualWinding.g34Winding_positive g34_phi_actual_hdual
    g34_phi_actual_hperiod (fun j _ ↦ actual_frame_conclusion j) G34ActualPins.retainedSeed
    G34ActualPins.retainedMarking G34ActualPins.retainedMarking_polarization
    G34ActualPins.retainedPeriod G34ActualPins.retainedPeriod_mapsTo
    G34ActualPins.retainedPeriod_filtration g34UnitGerm g34_hscale_unitGerm

/-! ### What the unconditional witness needs: the period supply -/

section PeriodSupply

variable (slitPin : G34SlitComparisonPin) (curvePin : G34CurvePeriodMarkPin slitPin)
  (appendixPin : G34PhiAppendixCellPin slitPin curvePin)

set_option maxHeartbeats 400000 in
/-- An analytic marked period of the actual retained Prym fibres with full rank: a seed, a
rational marking of the retained fibres respecting Top's quadratic action and polarization, a
period respecting Top's filtration (`weil_period_F` against `b60c_F` of the actual fibres), an open
germ at `0` on which the period is analytic, and a point of `SlitPatch ∩ germ` where its
derivative has rank `finrank Period`. It mentions no pin and no chart reading: only the actual
retained fibres `retainedPrymFibre`.
Source: G34 v1.5, §8.2, Proposition 8.5 (the rank conclusion of `g34_retained_periodMap_rank`). -/
def ActualRetainedPeriodImmersion : Prop :=
  ∃ (seed : wtr_Domain 4) (mark : G34RetainedPeriodPin.Marking seed),
    G34RetainedPeriodPin.RespectsQuadraticAction mark ∧
    G34RetainedPeriodPin.RespectsPolarization mark ∧
    ∃ (period : Base → Period) (germ : TopologicalSpace.Opens Base),
      (0 : Base) ∈ germ ∧
      G34RetainedPeriodPin.RespectsFiltration mark period ∧
      AnalyticOnNhd ℂ period (V ∩ (germ : Set Base)) ∧
      ∃ t₀ ∈ V ∩ (germ : Set Base),
        Module.finrank ℂ (LinearMap.range (fderiv ℂ period t₀ : Base →ₗ[ℂ] Period)) =
          Module.finrank ℂ Period

set_option maxHeartbeats 400000 in
/-- The witness needs the period supply, for every choice of Top's pins: a joint witness of the
amended binders with full rank at Top's constants yields `ActualRetainedPeriodImmersion`. That
Prop is the rank conclusion that `g34_retained_periodMap_rank` derives from the binders, for the
actual retained fibres, and main has no supplier of it (no analyticity and no derivative of
`G34ActualPins.retainedPeriod` or of any marked period of `retainedPrymFibre`). It is a missing
supplier, not a contradiction: an unconditional witness needs Proposition 8.5's analytic and rank
content; the binders `filtration_eq`, `han` and the rank are where it enters.
Source: G34 v1.5, §8.2, Proposition 8.5 (checked against source). -/
theorem witness_actual_yields_immersion :
    (∃ (winding : Braid →* Multiplicative (Fin 17 → ℚ))
        (seed : wtr_Domain 4) (mark : G34RetainedPeriodPin.Marking seed)
        (period : Base → Period) (limitPeriod : Base → Period)
        (positiveMark : G34RetainedPeriodPin.PositiveMarking)
        (principalPath : G34RetainedPeriodPin.PrincipalPaths slitPin)
        (germ : TopologicalSpace.Opens Base)
        (chart : (appendixPin.limitPullback →ₗ[ℂ] Ambient ⧸ appendixPin.limitPullback) ≃ₗ[ℂ] Period)
        (ψ : Base → Period) (columns : Fin 17 → Base → Period)
        (e : Base → Period ≃ₗ[ℂ] Period),
      AmendedTopBinders slitPin curvePin appendixPin winding seed mark period limitPeriod
          positiveMark principalPath germ chart ψ columns e ∧
        ∃ t₀ ∈ V ∩ (germ : Set Base),
          Module.finrank ℂ (LinearMap.range (fderiv ℂ period t₀ : Base →ₗ[ℂ] Period)) =
            Module.finrank ℂ Period) →
      ActualRetainedPeriodImmersion := by
  rintro ⟨_, seed, mark, period, _, _, _, germ, _, _, _, _,
    ⟨_, _, _, _, hJ, hpol, _, hfil, hgerm, _, han, _⟩, hrank⟩
  exact ⟨seed, mark, hJ, hpol, period, germ, hgerm, hfil, han, hrank⟩

end PeriodSupply

/-- Instance of the period supply's target shape: its rank value `finrank Period` is Top's `4 ^ 2`. -/
theorem finrank_period_eq : Module.finrank ℂ Period = 4 ^ 2 := by
  simp only [Module.finrank_fin_fun]

#print axioms AmendedTopBinders
#print axioms amendedTopBinders_iff
#print axioms amended_vhs_conjunct_actual
#print axioms actual_hdual
#print axioms actual_hperiod
#print axioms actual_frame_antecedent
#print axioms actual_frame_conclusion
#print axioms amendedTopBinders_frame_model_actual
#print axioms ActualRetainedPeriodImmersion
#print axioms witness_actual_yields_immersion
#print axioms finrank_period_eq

end HodgeLean.Foundations.Program.G34Native.G34PlaneWitnessActual
