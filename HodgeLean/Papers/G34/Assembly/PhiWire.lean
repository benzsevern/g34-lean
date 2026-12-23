module

public import HodgeLean.Papers.G34.Assembly.PhiWireProofs

@[expose] public section

/-!
# PHI-1 wiring unit W1: Top's `hdual` at `pinTransfer prymSlitPin Φ`

- `g34_phi1_of_chainC`: for every flat isomorphism `Φ` into the local system of F′2's datum
  (`rootData prymSlitPin.data`), Top's `hdual` text (`Assembly/PeriodMap.lean:912`, the `hdual`
  conjunct of `AmendedTopBinders`) holds at the slit pin `pinTransfer prymSlitPin Φ`. It is
  `G34LerayPin.g34_actual_hdual_leray` with the Leray pin replaced by `PinAt Φ`; at
  `Φ := G34LerayPin.prymFlatIsoLeray` it is that statement (checks module).

The law reads only the flatness of `Φ`, so chain C's `gmFlatIso` (C19) feeds it directly once it
exists (unit W3). It adds no hypothesis-form binder: its one binder is data.

Scope: claimed, the law for every flat `Φ`. Not claimed: the existence of chain C's `gmFlatIso`,
the re-pointed conjuncts of the Leray route at `PinAt Φ` (unit W2), any statement at
`G34ActualPins.slitComparison`.
Assembly instrument: assumes the listed premises; it is not evidence that they hold.
-/

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Program.G34Native

namespace HodgeLean.Papers.G34.G34PhiWire

local notation "hcoverActual" => MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
local notation "hmonoActual" => MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "walksActual" => printedCommonWindow_hasWalks hcoverActual hmonoActual
local notation "ActualPeriods" =>
  MarkedFullBasePrymTransport.periods hcoverActual hmonoActual walksActual
local notation "PinAt" Φ => G34ActualPinsGeo.pinTransfer G34PrymSlitDatum.prymSlitPin Φ
set_option quotPrecheck false in
local notation "RootAt" Φ =>
  MarkedPhiPoweredTransportSplit.rootData (G34ActualPinsGeo.pinTransfer G34PrymSlitDatum.prymSlitPin Φ).data

set_option maxHeartbeats 400000 in
/-- **PHI-1 wiring W1: Top's `hdual` at the slit pin `prymSlitPin` carried along a flat
isomorphism `Φ`.** The reference dual carries the monodromy around the `j`-th puncture to
transport along the same loop on `b2b_dualLocalSystem periods`. Implication from the flatness of
`Φ` (`Φ.flat`) and F′2's identity reading of the reference dual.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 (`lem:gm`)
first clause (l.467–469, checked against source) read with §3.2 Lemma 3.3 and §8.1 Lemma 8.2;
`G34ActualHdualGeo.reference_dual_pinTransfer`, `G34PrymSlitDatum.prymSlit_reference_dual`,
`G34ActualHdual.b2b_vhs_L`. -/
theorem g34_phi1_of_chainC {L' : d1_LocalSystem (boundary_punctured 17)}
    (Φ : L'.FlatIso (MarkedPhiPoweredTransportSplit.rootData G34PrymSlitDatum.prymSlitPin.data).variation.L) :
    ∀ j x, (g34_phi_actual_reference_dual (PinAt Φ))
        (boundary_monodromy (RootAt Φ).variation (fun _ ↦ (RootAt Φ).reference) j x) =
      (b2b_dualLocalSystem (ActualPeriods)).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (boundary_loop (fun _ ↦ (RootAt Φ).reference) j))))
        ((g34_phi_actual_reference_dual (PinAt Φ)) x) :=
  g34_phi1_of_chainC_aux Φ

end HodgeLean.Papers.G34.G34PhiWire

#print axioms HodgeLean.Papers.G34.G34PhiWire.g34_phi1_of_chainC
