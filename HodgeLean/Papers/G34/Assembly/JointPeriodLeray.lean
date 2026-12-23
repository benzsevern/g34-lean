module

public import HodgeLean.Papers.G34.Assembly.LerayPinCells
public import HodgeLean.Foundations.Program.G34Native.Assembly.BasePrymCellsForm
public import HodgeLean.Foundations.Program.G34Native.Assembly.JointPeriodScaled
public import HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymEndpointPolarization

@[expose] public section

/-!
# Cells form, joint mark and joint period at the Leray cells (Leray chain D, unit R5)

- `cellsReadsSlitForm_leray`: the marking of `G34LerayPinCells.jointAppendixCellsLeray` reads the
  slit polarization at the reference as a nonzero rational multiple `q` of the `ϑ`-coefficient of the
  cells' form. The body is that of `G34ActualCellsReadsSlitForm.jointAppendixCells_cellsReadsSlitForm`
  read at the root datum of the Leray pin: its comparison is `compare ∘ Ψ_Leray` (the polarization law
  of the carried datum is `G34ActualPinsGeo.transferCompare_polarization`, built from
  `d1_PolarizedVHS.transfer_Q_apply`), then the endpoint comparison at the root datum of `prymSlitPin`
  (`MarkedReferencePrymEndpoint.comparison_polarization`), then `basePrym_reads_cellsForm`.
- `jointRetainedMarkScaledLeray hq`: `gluedMarkScaled jointAppendixCellsLeray hq retainedSeed
  retainedMarking`, with `_quadratic` and `_polarization` from the generic
  `gluedMarkScaled_quadratic` / `gluedMarkScaled_polarization`.
- `jointPeriodScaledLeray hq hcells`: the normalized positive slit period of that marking, with
  `_mapsTo`, `_filtration` and `_unique` (body of `G34JointPeriodScaled.jointPeriodScaled*`, with
  `marked_normalized_positive_slit_period` and `period_eq_of_respectsFiltration` generic).

The pins rest on F′2's definitional variation clause (`prymSlitData.variation := PrymVHS`), which
stands in for `lem:gm` (G34 v1.5 TeX l.467–474) until chain C supplies `gmFlatIso`.

Scope: claimed, these definitions and laws at the Leray cells. Not claimed: analyticity and the
plane of the joint period (unit R6), the flat retained mark (unit R7), any other conjunct of
`AmendedTopBinders` at the Leray pins, the sheaf clause of `lem:gm` (chain C).
Assembly instrument: assumes the listed premises; it is not evidence that they hold.
-/

noncomputable section

open Set
open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Program.G34Native

namespace HodgeLean.Papers.G34.G34JointPeriodLeray

open G34RetainedMarkNonchoice (CellsReadsSlitForm gluedMarkScaled)
open MarkedReferencePrymEndpoint (boundaryAnchor marked_reference_prym_based_match)
open G34LerayPinCells (jointAppendixCellsLeray endpointComparisonPrym)
open G34PrymSlitDatum (prymSlitPin)
open G34LerayPin (slitComparisonPinLeray)

local notation "SDPrym" => MarkedPhiPoweredTransportSplit.rootData prymSlitPin.data
local notation "SDL" => MarkedPhiPoweredTransportSplit.rootData slitComparisonPinLeray.data
local notation "refL" => boundaryAnchor SDL
set_option quotPrecheck false in
local notation "LL" => (SDL).variation.L
local notation "Base" => (Fin 17 → ℂ)
local notation "Period" => (Fin (4 ^ 2) → ℂ)
local notation "Win" => (marked_smoothing_domain retainedSmoothingW)

set_option maxHeartbeats 400000 in
/-- The marking of `jointAppendixCellsLeray`, unfolded: the comparison of the Leray root datum
(`compare ∘ Ψ_Leray`), then the endpoint comparison at the root datum of `prymSlitPin`, then the
rational Appendix A coordinates.
Source: the definitions of `G34PhiAppendixCellPin.marking`, `G34ActualJointMark.canonicalPin`,
`G34ActualPinsGeoCells.appendixPinTransfer` and `G34LerayPinCells.appendixCellsPrym`. -/
theorem jointAppendixCellsLeray_marking_apply (v : (LL).fiber refL) :
    jointAppendixCellsLeray.marking v =
      jointAppendixCellsLeray.rationalCoordinates
        (endpointComparisonPrym ((SDL).compare refL (SDL).reference_pos v)) :=
  rfl

set_option maxHeartbeats 400000 in
/-- **The cells premise at the Leray cells**: the marking of `jointAppendixCellsLeray` reads the slit
polarization at the reference as a nonzero rational multiple `q` of the `ϑ`-coefficient of the
cells' form (the witness `q` of `basePrym_reads_cellsForm`). The pin rests on F′2's definitional
variation clause, which stands in for `lem:gm` until chain C supplies `gmFlatIso`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §7, Proposition 7.1 (Hermitian
form `= c h`, `c ∈ ℚˣ`, `K`-linear branch) and Lemma 7.2 (`h = ϑ𝒮`), at the pin of §8.1, Lemma 8.1
first clause (l.467–469, checked against source) read with §3.2 Lemma 3.3 and §8.1 Lemma 8.2;
`compare_polarization` of the carried datum (`G34ActualPinsGeo.transferCompare_polarization`),
`MarkedReferencePrymEndpoint.comparison_polarization`, `basePrym_reads_cellsForm`. -/
theorem cellsReadsSlitForm_leray :
    ∃ q : ℚ, q ≠ 0 ∧ CellsReadsSlitForm jointAppendixCellsLeray q := by
  obtain ⟨q, hq, hbase⟩ := G34BasePrymCellsForm.basePrym_reads_cellsForm jointAppendixCellsLeray
  refine ⟨q, hq, fun v v' ↦ ?_⟩
  rw [jointAppendixCellsLeray_marking_apply, jointAppendixCellsLeray_marking_apply]
  have h1 := (SDL).compare_polarization refL (SDL).reference_pos v v'
  have h2 := MarkedReferencePrymEndpoint.comparison_polarization SDPrym
    (marked_reference_prym_based_match SDPrym)
    ((SDL).compare refL (SDL).reference_pos v) ((SDL).compare refL (SDL).reference_pos v')
  have h3 := hbase (endpointComparisonPrym ((SDL).compare refL (SDL).reference_pos v))
    (endpointComparisonPrym ((SDL).compare refL (SDL).reference_pos v'))
  exact h1.trans (h2.trans h3)

/-! ### The scale-`q` joint retained marking at the Leray cells -/

set_option maxHeartbeats 400000 in
/-- **The joint retained marking at the Leray cells, scale `q`**: `unitMarkScaled` of
`jointAppendixCellsLeray` on the unit part, `G34ActualPins.retainedMarking` elsewhere. The pin rests
on F′2's definitional variation clause, which stands in for `lem:gm` until chain C supplies
`gmFlatIso`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 first clause
(l.467–469, checked against source) read with §8.1 Lemma 8.2 and Appendix A;
`G34RetainedMarkNonchoice.gluedMarkScaled`. -/
def jointRetainedMarkScaledLeray {q : ℚ} (hq : q ≠ 0) :
    G34RetainedPeriodPin.Marking G34ActualPins.retainedSeed :=
  gluedMarkScaled jointAppendixCellsLeray hq G34ActualPins.retainedSeed
    G34ActualPins.retainedMarking

set_option maxHeartbeats 400000 in
/-- The binder `hJ` for `jointRetainedMarkScaledLeray hq`, with no premise.
Source: `G34RetainedMarkNonchoice.gluedMarkScaled_quadratic`,
`G34ActualPins.retainedMarking_quadratic`. -/
theorem jointRetainedMarkScaledLeray_quadratic {q : ℚ} (hq : q ≠ 0) :
    G34RetainedPeriodPin.RespectsQuadraticAction (jointRetainedMarkScaledLeray hq) :=
  G34RetainedMarkNonchoice.gluedMarkScaled_quadratic _ hq _ _
    G34ActualPins.retainedMarking_quadratic

set_option maxHeartbeats 400000 in
/-- The binder `hpol` for `jointRetainedMarkScaledLeray hq`, given `CellsReadsSlitForm` at the
Leray cells and scale `q`.
Source: `G34RetainedMarkNonchoice.gluedMarkScaled_polarization`,
`G34ActualPins.retainedMarking_polarization`. -/
theorem jointRetainedMarkScaledLeray_polarization {q : ℚ} (hq : q ≠ 0)
    (hcells : CellsReadsSlitForm jointAppendixCellsLeray q) :
    G34RetainedPeriodPin.RespectsPolarization (jointRetainedMarkScaledLeray hq) :=
  G34RetainedMarkNonchoice.gluedMarkScaled_polarization _ hq _ _
    G34ActualPins.retainedMarking_polarization hcells

/-! ### The period of the scale-`q` joint marking at the Leray cells -/

set_option maxHeartbeats 400000 in
/-- The normalized positive slit period of `jointRetainedMarkScaledLeray hq`, with its two laws.
The pin rests on F′2's definitional variation clause, which stands in for `lem:gm` until chain C
supplies `gmFlatIso`.
Source: `marked_normalized_positive_slit_period`, `jointRetainedMarkScaledLeray_quadratic`,
`jointRetainedMarkScaledLeray_polarization`. -/
def jointPeriodScaledLerayPoint {q : ℚ} (hq : q ≠ 0)
    (hcells : CellsReadsSlitForm jointAppendixCellsLeray q) :=
  marked_normalized_positive_slit_period retainedSmoothingW retainedSmoothingSelector
    G34ActualPins.retainedSeed (jointRetainedMarkScaledLeray hq)
    (jointRetainedMarkScaledLeray_quadratic hq) (jointRetainedMarkScaledLeray_polarization hq hcells)

/-- **The retained period map of the scale-`q` joint marking at the Leray cells.** The pin rests on
F′2's definitional variation clause, which stands in for `lem:gm` until chain C supplies
`gmFlatIso`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 first clause
(l.467–469, checked against source) read with §3.2 Lemma 3.3 and §8.1 Lemma 8.2;
`marked_normalized_positive_slit_period` at `jointRetainedMarkScaledLeray hq`. -/
def jointPeriodScaledLeray {q : ℚ} (hq : q ≠ 0)
    (hcells : CellsReadsSlitForm jointAppendixCellsLeray q) : Base → Period :=
  (jointPeriodScaledLerayPoint hq hcells).val

/-- The binder `mapsTo` for `jointPeriodScaledLeray`.
Source: `marked_normalized_positive_slit_period` (first property). -/
theorem jointPeriodScaledLeray_mapsTo {q : ℚ} (hq : q ≠ 0)
    (hcells : CellsReadsSlitForm jointAppendixCellsLeray q) :
    MapsTo (jointPeriodScaledLeray hq hcells)
      (marked_smoothing_domain retainedSmoothingW : Set Base) (wtr_Domain 4 : Set Period) :=
  (jointPeriodScaledLerayPoint hq hcells).property.1

/-- The binder `filtration_eq` for `jointPeriodScaledLeray` at
`retainedMark := jointRetainedMarkScaledLeray hq`.
Source: `marked_normalized_positive_slit_period` (second property). -/
theorem jointPeriodScaledLeray_filtration {q : ℚ} (hq : q ≠ 0)
    (hcells : CellsReadsSlitForm jointAppendixCellsLeray q) :
    G34RetainedPeriodPin.RespectsFiltration (jointRetainedMarkScaledLeray hq)
      (jointPeriodScaledLeray hq hcells) :=
  (jointPeriodScaledLerayPoint hq hcells).property.2

/-- `jointPeriodScaledLeray` is the only period map respecting the filtration for
`jointRetainedMarkScaledLeray hq` on the retained window.
Source: `G34JointPeriodScaled.period_eq_of_respectsFiltration`,
`jointPeriodScaledLeray_filtration`. -/
theorem jointPeriodScaledLeray_unique {q : ℚ} (hq : q ≠ 0)
    (hcells : CellsReadsSlitForm jointAppendixCellsLeray q) {p : Base → Period}
    (hp : G34RetainedPeriodPin.RespectsFiltration (jointRetainedMarkScaledLeray hq) p) :
    ∀ t : Win, p t = jointPeriodScaledLeray hq hcells t :=
  G34JointPeriodScaled.period_eq_of_respectsFiltration hp
    (jointPeriodScaledLeray_filtration hq hcells)

end HodgeLean.Papers.G34.G34JointPeriodLeray

#print axioms HodgeLean.Papers.G34.G34JointPeriodLeray.jointAppendixCellsLeray_marking_apply
#print axioms HodgeLean.Papers.G34.G34JointPeriodLeray.cellsReadsSlitForm_leray
#print axioms HodgeLean.Papers.G34.G34JointPeriodLeray.jointRetainedMarkScaledLeray
#print axioms HodgeLean.Papers.G34.G34JointPeriodLeray.jointRetainedMarkScaledLeray_quadratic
#print axioms HodgeLean.Papers.G34.G34JointPeriodLeray.jointRetainedMarkScaledLeray_polarization
#print axioms HodgeLean.Papers.G34.G34JointPeriodLeray.jointPeriodScaledLerayPoint
#print axioms HodgeLean.Papers.G34.G34JointPeriodLeray.jointPeriodScaledLeray
#print axioms HodgeLean.Papers.G34.G34JointPeriodLeray.jointPeriodScaledLeray_mapsTo
#print axioms HodgeLean.Papers.G34.G34JointPeriodLeray.jointPeriodScaledLeray_filtration
#print axioms HodgeLean.Papers.G34.G34JointPeriodLeray.jointPeriodScaledLeray_unique
