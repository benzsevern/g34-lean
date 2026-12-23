module

public import HodgeLean.Papers.G34.Assembly.JointPeriodAt
public import HodgeLean.Foundations.Program.G34Native.Assembly.PlaneFlatSupply

@[expose] public section

/-!
# The flat retained mark at `pinTransfer prymSlitPin Φ` (PHI-1 wiring unit W2, R7 at `Φ`)

Unit R7 (`FlatRetainedMarkLeray.lean`) restated for a variable flat isomorphism `Φ`:

- `reference_eq_at Φ`: the reference of the root datum of `PinAt Φ` is the root plumbing reference
  `i`, by definition (the carried datum keeps the reference of the root datum of `prymSlitPin`).
- `flatRetainedMark_at Φ`: `G34PlaneFlatSupply.flatRetainedMark_gluedMarkScaled` at
  `jointAppendixCellsAt Φ`.

At `Φ := prymFlatIsoLeray` these are R7's Leray statements (checks module
`JointPeriodAtChecks.lean`).

Scope: claimed, these statements for every flat `Φ`. Not claimed: the existence of chain C's
`gmFlatIso` (unit W3).
Assembly instrument: assumes the listed premises; it is not evidence that they hold.
-/

noncomputable section

open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Program HodgeLean.Foundations.Program.G34Native

namespace HodgeLean.Papers.G34.G34FlatRetainedMarkAt

open G34PinCellsAt (jointAppendixCellsAt)
open G34JointPeriodAt (jointRetainedMarkScaledAt)
open G34PlaneChartTransitionFlat (FlatRetainedMark)

local notation "Base" => (Fin 17 → ℂ)
local notation "V" => (marked_smoothing_domain retainedSmoothingW : Set Base)
local notation "PinAt" Φ => G34ActualPinsGeo.pinTransfer G34PrymSlitDatum.prymSlitPin Φ
set_option quotPrecheck false in
local notation "RootAt" Φ =>
  MarkedPhiPoweredTransportSplit.rootData (G34ActualPinsGeo.pinTransfer G34PrymSlitDatum.prymSlitPin Φ).data

variable {L' : d1_LocalSystem (boundary_punctured 17)}
  (Φ : L'.FlatIso (MarkedPhiPoweredTransportSplit.rootData G34PrymSlitDatum.prymSlitPin.data).variation.L)

set_option maxHeartbeats 400000 in
/-- **The reference law at `PinAt Φ`**: the reference of the root datum of `PinAt Φ` is the root
plumbing reference `i`, by definition (the carried datum keeps the reference of the root datum of
`prymSlitPin`), for every `Φ`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 first clause
(l.467–469, checked against source) read with §3.2 Lemma 3.3 and §8.1 Lemma 8.2 (the base point
`i` of the root plumbing); the definitions of `G34ActualPinsGeo.pinTransfer`,
`G34ActualPinsGeo.dataTransfer` and `G34PrymSlitDatum.prymSlitData`. -/
theorem reference_eq_at : (RootAt Φ).reference = markedRootPlumbingReference :=
  rfl

set_option maxHeartbeats 400000 in
/-- **The flat retained mark at `jointAppendixCellsAt Φ` (F4 at `PinAt Φ`).** The joint retained
marking `jointRetainedMarkScaledAt Φ hq` is flat on `V ∩ germ` (any germ, any `hscale`) with
reference marking `m₀ := scaledReferenceMark (jointAppendixCellsAt Φ) hq retainedSeed`: at every
slit chart point it is `compare ∘ τ⁻¹ ∘ m₀`. The mark is built at the carried cells, so no
pin-transfer cancellation lemma enters.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 first clause
(l.467–469, checked against source) read with §3.2 Lemma 3.3 and §8.1 Lemma 8.2 (period marks and
the appendix cells at the pin); `G34PlaneFlatSupply.flatRetainedMark_gluedMarkScaled`,
`reference_eq_at`. -/
theorem flatRetainedMark_at {q : ℚ} (hq : q ≠ 0) (germ : TopologicalSpace.Opens Base)
    (hscale : ∀ u ∈ V ∩ (germ : Set Base),
      (fun j ↦ u j / ((RootAt Φ).radius : ℂ)) ∈ boundary_punctured 17) :
    FlatRetainedMark (PinAt Φ) G34ActualPins.retainedSeed
      (jointRetainedMarkScaledAt Φ hq) germ hscale
      (G34PlaneFlatSupply.scaledReferenceMark (jointAppendixCellsAt Φ) hq
        G34ActualPins.retainedSeed) :=
  G34PlaneFlatSupply.flatRetainedMark_gluedMarkScaled (reference_eq_at Φ) _ hq _ _ germ hscale

end HodgeLean.Papers.G34.G34FlatRetainedMarkAt

#print axioms HodgeLean.Papers.G34.G34FlatRetainedMarkAt.reference_eq_at
#print axioms HodgeLean.Papers.G34.G34FlatRetainedMarkAt.flatRetainedMark_at
