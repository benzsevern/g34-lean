module

public import HodgeLean.Papers.G34.Assembly.JointPeriodAt
public import HodgeLean.Papers.G34.Assembly.JointPeriodLerayPlane

@[expose] public section

/-!
# The flat plane formula of the joint period at `pinTransfer prymSlitPin Φ` (PHI-1 wiring unit W2, R6 at `Φ`)

Unit R6's plane formula (`JointPeriodLerayPlane.lean`) restated for a variable flat isomorphism
`Φ`: `jointPeriodScaledAt_plane_unit Φ` is the pin-generic
`G34JointPeriodLerayPlane.plane_unit_of_filtration` (its slit pin is a variable, so it does not
read the Leray pin) at `jointAppendixCellsAt Φ` and `jointPeriodScaledAt_filtration Φ`.

At `Φ := prymFlatIsoLeray` this is R6's Leray statement (checks module `JointPeriodAtChecks.lean`).

Scope: claimed, this statement for every flat `Φ`. Not claimed: analyticity (next module), the
existence of chain C's `gmFlatIso` (unit W3).
Assembly instrument: assumes the listed premises; it is not evidence that they hold.
-/

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Program.G34Native
open scoped TensorProduct

namespace HodgeLean.Papers.G34.G34JointPeriodAtPlane

open G34RetainedMarkNonchoice G34PositivePart G34ModelCoordinates G34ModelRetainedMark
open G34JointPeriodLerayPlane (refPosOf unitBasePosOf plane_unit_of_filtration)
open G34PinCellsAt (jointAppendixCellsAt)
open G34JointPeriodAt (jointPeriodScaledAt jointPeriodScaledAt_filtration)

local notation "Win" => (marked_smoothing_domain retainedSmoothingW)
local notation "PinAt" Φ => G34ActualPinsGeo.pinTransfer G34PrymSlitDatum.prymSlitPin Φ
set_option quotPrecheck false in
local notation "RootAt" Φ =>
  MarkedPhiPoweredTransportSplit.rootData (G34ActualPinsGeo.pinTransfer G34PrymSlitDatum.prymSlitPin Φ).data

variable {L' : d1_LocalSystem (boundary_punctured 17)}
  (Φ : L'.FlatIso (MarkedPhiPoweredTransportSplit.rootData G34PrymSlitDatum.prymSlitPin.data).variation.L)

set_option maxHeartbeats 400000 in
/-- **The flat plane formula of the joint period at `jointAppendixCellsAt Φ`, on the unit part**:
the graph plane of `jointPeriodScaledAt Φ hq hcells t`, read in the cells coordinates through
`cellsSimilitude q⁻¹ ∘ modelCoords retainedSeed` and the homology identification, is the flat
transport of `F¹` from the rescaled point `t / r` to the reference over the positive region, read
through the marking of `jointAppendixCellsAt Φ`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 first clause
(l.467–469, checked against source) read with §3.2 Lemma 3.3 and §8.1 Lemma 8.2, and §6, proof of
Theorem `thm:transfer`, l.369 (period map from one marking transported over a simply connected
polydisc); `G34JointPeriodLerayPlane.plane_unit_of_filtration` at
`jointPeriodScaledAt_filtration`. -/
theorem jointPeriodScaledAt_plane_unit {q : ℚ} (hq : q ≠ 0)
    (hcells : CellsReadsSlitForm (jointAppendixCellsAt Φ) q) {t : Win}
    (hu : UnitPart (PinAt Φ) t) :
    (weil_period_F (weil_period_normalization 3 1)
        (wtr_toMat 4 (jointPeriodScaledAt Φ hq hcells t))).map
      (((modelCoords G34ActualPins.retainedSeed).trans
          ((cellsSimilitudeEquiv (ratCast_ne_zero' hq)).restrictScalars ℚ).symm).toLinearMap.baseChange
            ℂ ∘ₗ
        (weil_period_homologyEquiv 3 1 (by norm_num) G34ActualPins.retainedSeed).toLinearMap) =
      (((RootAt Φ).variation.F 1 (unitBase hu)).map
        ((RootAt Φ).variation.L.flatTransport posPart posPart_isSimplyConnected (unitBasePosOf hu)
          (refPosOf (PinAt Φ))).toLinearMap).map
          ((jointAppendixCellsAt Φ).marking.toLinearMap.baseChange ℂ) :=
  plane_unit_of_filtration (jointAppendixCellsAt Φ) hq G34ActualPins.retainedSeed
    G34ActualPins.retainedMarking (jointPeriodScaledAt_filtration Φ hq hcells) hu

end HodgeLean.Papers.G34.G34JointPeriodAtPlane

#print axioms HodgeLean.Papers.G34.G34JointPeriodAtPlane.jointPeriodScaledAt_plane_unit
