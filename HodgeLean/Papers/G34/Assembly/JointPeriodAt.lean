module

public import HodgeLean.Papers.G34.Assembly.PinCellsAt
public import HodgeLean.Foundations.Program.G34Native.Assembly.BasePrymCellsForm
public import HodgeLean.Foundations.Program.G34Native.Assembly.JointPeriodScaled
public import HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymEndpointPolarization

@[expose] public section

/-!
# Cells premise, joint mark and joint period at `pinTransfer prymSlitPin Φ` (PHI-1 wiring unit W2, R5 at `Φ`)

Unit R5 (`JointPeriodLeray.lean`) restated for a variable flat isomorphism `Φ`:

- `cellsReadsSlitForm_at Φ`: the marking of `jointAppendixCellsAt Φ` reads the slit polarization at
  the reference as a nonzero rational multiple of the `ϑ`-coefficient of the cells' form.
- `jointRetainedMarkScaledAt Φ hq` with its laws `_quadratic`, `_polarization`, and the joint
  period `jointPeriodScaledAt Φ hq hcells` with `_mapsTo`, `_filtration`, `_unique`.

At `Φ := prymFlatIsoLeray` these are R5's Leray statements (checks module
`JointPeriodAtChecks.lean`).

Scope: claimed, these statements for every flat `Φ`. Not claimed: the plane formula and
analyticity (unit R6 at `Φ`), the existence of chain C's `gmFlatIso` (unit W3).
Assembly instrument: assumes the listed premises; it is not evidence that they hold.
-/

noncomputable section

open Set
open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Program.G34Native

namespace HodgeLean.Papers.G34.G34JointPeriodAt

open G34RetainedMarkNonchoice (CellsReadsSlitForm gluedMarkScaled)
open MarkedReferencePrymEndpoint (boundaryAnchor marked_reference_prym_based_match)
open G34LerayPinCells (endpointComparisonPrym)
open G34PinCellsAt (jointAppendixCellsAt)
open G34PrymSlitDatum (prymSlitPin)

local notation "SDPrym" => MarkedPhiPoweredTransportSplit.rootData prymSlitPin.data
set_option quotPrecheck false in
local notation "RootAt" Φ =>
  MarkedPhiPoweredTransportSplit.rootData (G34ActualPinsGeo.pinTransfer G34PrymSlitDatum.prymSlitPin Φ).data
local notation "Base" => (Fin 17 → ℂ)
local notation "Period" => (Fin (4 ^ 2) → ℂ)
local notation "Win" => (marked_smoothing_domain retainedSmoothingW)
set_option hygiene false in
local notation "D" => MarkedPhiPoweredTransportSplit.rootData slitPin.data
set_option hygiene false in
local notation "ref" => boundaryAnchor (MarkedPhiPoweredTransportSplit.rootData slitPin.data)

variable {L' : d1_LocalSystem (boundary_punctured 17)}
  (Φ : L'.FlatIso (MarkedPhiPoweredTransportSplit.rootData G34PrymSlitDatum.prymSlitPin.data).variation.L)

/-! ### The marking unfolded, the slit pin a variable -/

section Generic

variable {slitPin : G34SlitComparisonPin} {curvePin : G34CurvePeriodMarkPin slitPin}

set_option maxHeartbeats 400000 in
/-- The marking of an appendix cell pin, unfolded: the comparison of the root datum, then the
endpoint comparison, then the rational Appendix A coordinates. Stated with the slit pin a
variable: at `jointAppendixCellsAt Φ` the same `rfl` times out, while
this instance of the generic law checks at once.
Source: the definition of `G34PhiAppendixCellPin.marking`. -/
theorem marking_apply_of (p : G34PhiAppendixCellPin slitPin curvePin)
    (v : (D).variation.L.fiber ref) :
    p.marking v =
      p.rationalCoordinates (p.endpointComparison ((D).compare ref (D).reference_pos v)) :=
  rfl

end Generic

set_option maxHeartbeats 400000 in
/-- The marking of `jointAppendixCellsAt Φ`, unfolded: the comparison of the carried root datum
(`compare ∘ Φ`), then the endpoint comparison, then the rational Appendix A coordinates.
Source: `marking_apply_of`. -/
theorem jointAppendixCellsAt_marking_apply
    (v : (RootAt Φ).variation.L.fiber (boundaryAnchor (RootAt Φ))) :
    (jointAppendixCellsAt Φ).marking v =
      (jointAppendixCellsAt Φ).rationalCoordinates ((jointAppendixCellsAt Φ).endpointComparison
        ((RootAt Φ).compare (boundaryAnchor (RootAt Φ)) (RootAt Φ).reference_pos v)) :=
  marking_apply_of (jointAppendixCellsAt Φ) v

set_option maxHeartbeats 400000 in
/-- The endpoint comparison of `jointAppendixCellsAt Φ` is that of the root datum of
`prymSlitPin`, for every `Φ`.
Source: the definitions of `jointAppendixCellsAt`, `G34ActualJointMark.canonicalPin`,
`G34ActualPinsGeoCells.appendixPinTransfer` and `G34LerayPinCells.appendixCellsPrym`. -/
theorem jointAppendixCellsAt_endpointComparison :
    (jointAppendixCellsAt Φ).endpointComparison = endpointComparisonPrym :=
  rfl

set_option maxHeartbeats 400000 in
/-- **The cells premise at `jointAppendixCellsAt Φ`**: its marking reads the slit polarization at
the reference as a nonzero rational multiple `q` of the `ϑ`-coefficient of the cells' form (the
witness `q` of `basePrym_reads_cellsForm`).
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §7, Proposition 7.1 (Hermitian
form `= c h`, `c ∈ ℚˣ`, `K`-linear branch) and Lemma 7.2 (`h = ϑ𝒮`), at the pin of §8.1, Lemma 8.1
first clause (l.467–469, checked against source) read with §3.2 Lemma 3.3 and §8.1 Lemma 8.2;
`compare_polarization` of the carried datum (`G34ActualPinsGeo.transferCompare_polarization`),
`MarkedReferencePrymEndpoint.comparison_polarization`, `basePrym_reads_cellsForm`. -/
theorem cellsReadsSlitForm_at :
    ∃ q : ℚ, q ≠ 0 ∧ CellsReadsSlitForm (jointAppendixCellsAt Φ) q := by
  obtain ⟨q, hq, hbase⟩ := G34BasePrymCellsForm.basePrym_reads_cellsForm (jointAppendixCellsAt Φ)
  refine ⟨q, hq, fun v v' ↦ ?_⟩
  rw [jointAppendixCellsAt_marking_apply, jointAppendixCellsAt_marking_apply]
  have h1 := (RootAt Φ).compare_polarization (boundaryAnchor (RootAt Φ)) (RootAt Φ).reference_pos
    v v'
  have h2 := MarkedReferencePrymEndpoint.comparison_polarization SDPrym
    (marked_reference_prym_based_match SDPrym)
    ((RootAt Φ).compare (boundaryAnchor (RootAt Φ)) (RootAt Φ).reference_pos v)
    ((RootAt Φ).compare (boundaryAnchor (RootAt Φ)) (RootAt Φ).reference_pos v')
  have h3 := hbase
    ((jointAppendixCellsAt Φ).endpointComparison
      ((RootAt Φ).compare (boundaryAnchor (RootAt Φ)) (RootAt Φ).reference_pos v))
    ((jointAppendixCellsAt Φ).endpointComparison
      ((RootAt Φ).compare (boundaryAnchor (RootAt Φ)) (RootAt Φ).reference_pos v'))
  exact h1.trans (h2.trans h3)

/-! ### The scale-`q` joint retained marking at `jointAppendixCellsAt Φ` -/

set_option maxHeartbeats 400000 in
/-- **The joint retained marking at `jointAppendixCellsAt Φ`, scale `q`**: `unitMarkScaled` of
`jointAppendixCellsAt Φ` on the unit part, `G34ActualPins.retainedMarking` elsewhere.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 first clause
(l.467–469, checked against source) read with §8.1 Lemma 8.2 and Appendix A;
`G34RetainedMarkNonchoice.gluedMarkScaled`. -/
def jointRetainedMarkScaledAt {q : ℚ} (hq : q ≠ 0) :
    G34RetainedPeriodPin.Marking G34ActualPins.retainedSeed :=
  gluedMarkScaled (jointAppendixCellsAt Φ) hq G34ActualPins.retainedSeed
    G34ActualPins.retainedMarking

set_option maxHeartbeats 400000 in
/-- The binder `hJ` for `jointRetainedMarkScaledAt Φ hq`, with no premise.
Source: `G34RetainedMarkNonchoice.gluedMarkScaled_quadratic`,
`G34ActualPins.retainedMarking_quadratic`. -/
theorem jointRetainedMarkScaledAt_quadratic {q : ℚ} (hq : q ≠ 0) :
    G34RetainedPeriodPin.RespectsQuadraticAction (jointRetainedMarkScaledAt Φ hq) :=
  G34RetainedMarkNonchoice.gluedMarkScaled_quadratic _ hq _ _
    G34ActualPins.retainedMarking_quadratic

set_option maxHeartbeats 400000 in
/-- The binder `hpol` for `jointRetainedMarkScaledAt Φ hq`, given `CellsReadsSlitForm` at
`jointAppendixCellsAt Φ` and scale `q`.
Source: `G34RetainedMarkNonchoice.gluedMarkScaled_polarization`,
`G34ActualPins.retainedMarking_polarization`. -/
theorem jointRetainedMarkScaledAt_polarization {q : ℚ} (hq : q ≠ 0)
    (hcells : CellsReadsSlitForm (jointAppendixCellsAt Φ) q) :
    G34RetainedPeriodPin.RespectsPolarization (jointRetainedMarkScaledAt Φ hq) :=
  G34RetainedMarkNonchoice.gluedMarkScaled_polarization _ hq _ _
    G34ActualPins.retainedMarking_polarization hcells

/-! ### The period of the scale-`q` joint marking at `jointAppendixCellsAt Φ` -/

set_option maxHeartbeats 400000 in
/-- The normalized positive slit period of `jointRetainedMarkScaledAt Φ hq`, with its two laws.
Source: `marked_normalized_positive_slit_period`, `jointRetainedMarkScaledAt_quadratic`,
`jointRetainedMarkScaledAt_polarization`. -/
def jointPeriodScaledAtPoint {q : ℚ} (hq : q ≠ 0)
    (hcells : CellsReadsSlitForm (jointAppendixCellsAt Φ) q) :=
  marked_normalized_positive_slit_period retainedSmoothingW retainedSmoothingSelector
    G34ActualPins.retainedSeed (jointRetainedMarkScaledAt Φ hq)
    (jointRetainedMarkScaledAt_quadratic Φ hq) (jointRetainedMarkScaledAt_polarization Φ hq hcells)

/-- **The retained period map of the scale-`q` joint marking at `jointAppendixCellsAt Φ`.**
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 first clause
(l.467–469, checked against source) read with §3.2 Lemma 3.3 and §8.1 Lemma 8.2;
`marked_normalized_positive_slit_period` at `jointRetainedMarkScaledAt Φ hq`. -/
def jointPeriodScaledAt {q : ℚ} (hq : q ≠ 0)
    (hcells : CellsReadsSlitForm (jointAppendixCellsAt Φ) q) : Base → Period :=
  (jointPeriodScaledAtPoint Φ hq hcells).val

/-- The binder `mapsTo` for `jointPeriodScaledAt Φ`.
Source: `marked_normalized_positive_slit_period` (first property). -/
theorem jointPeriodScaledAt_mapsTo {q : ℚ} (hq : q ≠ 0)
    (hcells : CellsReadsSlitForm (jointAppendixCellsAt Φ) q) :
    MapsTo (jointPeriodScaledAt Φ hq hcells)
      (marked_smoothing_domain retainedSmoothingW : Set Base) (wtr_Domain 4 : Set Period) :=
  (jointPeriodScaledAtPoint Φ hq hcells).property.1

/-- The binder `filtration_eq` for `jointPeriodScaledAt Φ` at
`retainedMark := jointRetainedMarkScaledAt Φ hq`.
Source: `marked_normalized_positive_slit_period` (second property). -/
theorem jointPeriodScaledAt_filtration {q : ℚ} (hq : q ≠ 0)
    (hcells : CellsReadsSlitForm (jointAppendixCellsAt Φ) q) :
    G34RetainedPeriodPin.RespectsFiltration (jointRetainedMarkScaledAt Φ hq)
      (jointPeriodScaledAt Φ hq hcells) :=
  (jointPeriodScaledAtPoint Φ hq hcells).property.2

/-- `jointPeriodScaledAt Φ` is the only period map respecting the filtration for
`jointRetainedMarkScaledAt Φ hq` on the retained window.
Source: `G34JointPeriodScaled.period_eq_of_respectsFiltration`,
`jointPeriodScaledAt_filtration`. -/
theorem jointPeriodScaledAt_unique {q : ℚ} (hq : q ≠ 0)
    (hcells : CellsReadsSlitForm (jointAppendixCellsAt Φ) q) {p : Base → Period}
    (hp : G34RetainedPeriodPin.RespectsFiltration (jointRetainedMarkScaledAt Φ hq) p) :
    ∀ t : Win, p t = jointPeriodScaledAt Φ hq hcells t :=
  G34JointPeriodScaled.period_eq_of_respectsFiltration hp
    (jointPeriodScaledAt_filtration Φ hq hcells)

end HodgeLean.Papers.G34.G34JointPeriodAt

#print axioms HodgeLean.Papers.G34.G34JointPeriodAt.marking_apply_of
#print axioms HodgeLean.Papers.G34.G34JointPeriodAt.jointAppendixCellsAt_marking_apply
#print axioms HodgeLean.Papers.G34.G34JointPeriodAt.jointAppendixCellsAt_endpointComparison
#print axioms HodgeLean.Papers.G34.G34JointPeriodAt.cellsReadsSlitForm_at
#print axioms HodgeLean.Papers.G34.G34JointPeriodAt.jointRetainedMarkScaledAt
#print axioms HodgeLean.Papers.G34.G34JointPeriodAt.jointRetainedMarkScaledAt_quadratic
#print axioms HodgeLean.Papers.G34.G34JointPeriodAt.jointRetainedMarkScaledAt_polarization
#print axioms HodgeLean.Papers.G34.G34JointPeriodAt.jointPeriodScaledAtPoint
#print axioms HodgeLean.Papers.G34.G34JointPeriodAt.jointPeriodScaledAt
#print axioms HodgeLean.Papers.G34.G34JointPeriodAt.jointPeriodScaledAt_mapsTo
#print axioms HodgeLean.Papers.G34.G34JointPeriodAt.jointPeriodScaledAt_filtration
#print axioms HodgeLean.Papers.G34.G34JointPeriodAt.jointPeriodScaledAt_unique
