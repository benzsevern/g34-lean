module

public import HodgeLean.Papers.G34.Assembly.PrymSlitPin
public import HodgeLean.Papers.G34.Assembly.ActualHdualGeo

@[expose] public section

/-!
# The Leray slit pin (Leray chain D, unit F′3): definitions

- `prymFlatIsoLeray`: unit G1's flat isomorphism `Ψ : L_geo^Prym ≅ b2b_dualLocalSystem H`
  (`G34ActualPinsGeo.prymFlatIso`), followed by the flat isomorphism read from the generic
  identification `(b2b_vhs …).L = b2b_dualLocalSystem H` (`G34ActualHdual.b2b_vhs_L`), with target
  the local system of the choice-free datum of unit F′2.
- `slitComparisonPinLeray`: the choice-free pin `G34PrymSlitDatum.prymSlitPin` carried to
  `L_geo^Prym` along `prymFlatIsoLeray` (`G34ActualPinsGeo.pinTransfer`).

The pin rests on F′2's definitional variation clause (`prymSlitData.variation := PrymVHS`), which
stands in for `lem:gm` (G34 v1.5 TeX l.467–474) until chain C supplies `gmFlatIso`.

Assembly instrument: definitions only.
-/

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Program.G34Native

namespace HodgeLean.Papers.G34.G34LerayPin

open PrymCohomology (prymCohomology)

local notation "hcoverActual" => MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
local notation "hmonoActual" => MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "walksActual" => printedCommonWindow_hasWalks hcoverActual hmonoActual
local notation "ActualPeriods" =>
  MarkedFullBasePrymTransport.periods hcoverActual hmonoActual walksActual

set_option maxHeartbeats 400000 in
/-- `Ψ_Leray : L_geo^Prym ≅ (rootData prymSlitPin.data).variation.L`: G1's flat isomorphism
`prymFlatIso` followed by the flat isomorphism read from the generic definitional identification
`G34ActualHdual.b2b_vhs_L` of the local system of the Prym period VHS. No chosen datum is read.
The target rests on F′2's definitional variation clause, which stands in for `lem:gm`
(G34 v1.5 TeX l.467–474) until chain C supplies `gmFlatIso`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, l.465–469 (checked
against source); `G34ActualPinsGeo.prymFlatIso`, `G34ActualHdual.b2b_vhs_L`. -/
def prymFlatIsoLeray : (prymCohomology hcoverActual hmonoActual walksActual).FlatIso
    (MarkedPhiPoweredTransportSplit.rootData G34PrymSlitDatum.prymSlitPin.data).variation.L :=
  (G34ActualPinsGeo.prymFlatIso hcoverActual hmonoActual walksActual).trans
    (d1_LocalSystem.FlatIso.ofEq (G34ActualHdual.b2b_vhs_L (ActualPeriods)
      (MarkedFullBasePrymTransport.filtration hcoverActual hmonoActual walksActual)
      (MarkedFullBasePrymTransport.form hcoverActual hmonoActual walksActual)
      actual_t1_polarized_family).symm)

set_option maxHeartbeats 400000 in
/-- **The Leray slit pin**: the choice-free pin `prymSlitPin` carried to `L_geo^Prym` along
`prymFlatIsoLeray`. The pin rests on F′2's definitional variation clause, which stands in for
`lem:gm` (G34 v1.5 TeX l.467–474) until chain C supplies `gmFlatIso`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 first
clause (l.467–469, checked against source) read with §3.2 Lemma 3.3 and §8.1 Lemma 8.2;
`G34ActualPinsGeo.pinTransfer`, `G34PrymSlitDatum.prymSlitPin`, `prymFlatIsoLeray`. -/
def slitComparisonPinLeray : G34SlitComparisonPin :=
  G34ActualPinsGeo.pinTransfer G34PrymSlitDatum.prymSlitPin prymFlatIsoLeray

end HodgeLean.Papers.G34.G34LerayPin
