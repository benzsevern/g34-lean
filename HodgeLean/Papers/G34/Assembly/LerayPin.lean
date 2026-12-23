module

public import HodgeLean.Papers.G34.Assembly.LerayPinProofs

@[expose] public section

/-!
# The Leray slit pin and Top's `hdual` there (Leray chain D, unit F′3)

- `prymFlatIsoLeray`, `slitComparisonPinLeray` (definitions module): F′2's choice-free pin
  `prymSlitPin` carried to `L_geo^Prym` along G1's `Ψ` followed by the generic identification
  `G34ActualHdual.b2b_vhs_L`.
- `reference_dual_leray`: at the Leray pin the reference dual is G1's map `prymCohomologyMap` at the
  reference fibre.
- `g34_actual_hdual_leray`: the D3 text (`Assembly/ActualHdual.lean:121`) at
  `slitComparisonPinLeray`: the reference dual carries the monodromy around the `j`-th puncture to
  transport along the same loop on `b2b_dualLocalSystem periods`.

The pin rests on F′2's definitional variation clause, which stands in for `lem:gm`
(G34 v1.5 TeX l.467–474) until chain C supplies `gmFlatIso`. No chosen slit datum is read: the
route uses `prymSlitPin`, G1's `prymFlatIso` and `prymCohomology_iso`, and the generic layer of
units G3 and G4 (`pinTransfer`, `reference_dual_pinTransfer`).

Scope: claimed, these definitions and the two laws at the actual family. Not claimed: the sheaf
clause of `lem:gm` (chain C), the re-pointed conjuncts (units R1–R7), any statement at
`G34ActualPins.slitComparison` or `G34ActualPinsGeo.slitComparisonPinGeo`.
Assembly instrument: assumes the listed premises; it is not evidence that they hold.
-/

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Program.G34Native

namespace HodgeLean.Papers.G34.G34LerayPin

open MarkedReferencePrymEndpoint (boundaryAnchor)
open PrymCohomology (prymCohomology prymCohomologyMap)

local notation "hcoverActual" => MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
local notation "hmonoActual" => MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "walksActual" => printedCommonWindow_hasWalks hcoverActual hmonoActual
local notation "ActualPeriods" =>
  MarkedFullBasePrymTransport.periods hcoverActual hmonoActual walksActual
local notation "rootLeray" =>
  MarkedPhiPoweredTransportSplit.rootData slitComparisonPinLeray.data

set_option maxHeartbeats 400000 in
/-- **The reference dual at the Leray pin is G1's map.** At `slitComparisonPinLeray` the reference
dual is `prymCohomologyMap` at the reference fibre (`Ψ_ref`). The pin rests on F′2's definitional
variation clause, which stands in for `lem:gm` (G34 v1.5 TeX l.467–474) until chain C supplies
`gmFlatIso`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, l.465–469 and
Lemma 8.2 (checked against source); `G34ActualHdualGeo.reference_dual_pinTransfer`,
`G34PrymSlitDatum.prymSlit_reference_dual`, `prymFlatIsoLeray_heq`. -/
theorem reference_dual_leray
    (x : (prymCohomology hcoverActual hmonoActual walksActual).fiber (boundaryAnchor (rootLeray))) :
    g34_phi_actual_reference_dual slitComparisonPinLeray x =
      prymCohomologyMap hcoverActual hmonoActual walksActual (boundaryAnchor (rootLeray)) x :=
  reference_dual_leray_aux x

set_option maxHeartbeats 400000 in
/-- **Unit F′3: Top's `hdual` at the Leray slit pin.** The D3 text
(`Assembly/ActualHdual.lean:121`) with the pin `slitComparisonPinLeray`: the reference dual
carries the monodromy of the Leray datum around the `j`-th puncture to transport along the same
loop on `b2b_dualLocalSystem periods`; it is the flatness of G1's `Ψ` along the meridian. The pin
rests on F′2's definitional variation clause, which stands in for `lem:gm` (G34 v1.5 TeX
l.467–474) until chain C supplies `gmFlatIso`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 (`lem:gm`)
first clause (l.467–469, checked against source) read with §3.2 Lemma 3.3 and §8.1 Lemma 8.2;
`reference_dual_leray`, `PrymCohomology.prymCohomology_iso` (G1's flatness). -/
theorem g34_actual_hdual_leray :
    ∀ j x, (g34_phi_actual_reference_dual slitComparisonPinLeray)
        (boundary_monodromy (rootLeray).variation (fun _ ↦ (rootLeray).reference) j x) =
      (b2b_dualLocalSystem (ActualPeriods)).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (boundary_loop (fun _ ↦ (rootLeray).reference) j))))
        ((g34_phi_actual_reference_dual slitComparisonPinLeray) x) :=
  g34_actual_hdual_leray_aux

end HodgeLean.Papers.G34.G34LerayPin

#print axioms HodgeLean.Papers.G34.G34LerayPin.prymFlatIsoLeray
#print axioms HodgeLean.Papers.G34.G34LerayPin.slitComparisonPinLeray
#print axioms HodgeLean.Papers.G34.G34LerayPin.reference_dual_leray
#print axioms HodgeLean.Papers.G34.G34LerayPin.g34_actual_hdual_leray
