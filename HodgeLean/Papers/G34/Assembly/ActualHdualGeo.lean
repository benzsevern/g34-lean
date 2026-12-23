module

public import HodgeLean.Papers.G34.Assembly.ActualHdualGeoProofs

@[expose] public section

/-!
# Top's `hdual` at the geometric slit pin (Leray chain S, unit G4)

`g34_actual_hdual_geo` is the text of Top's `hdual` (the D3 statement at
`Assembly/ActualHdual.lean:121`, which the `hdual` conjunct at
`Assembly/PlaneAmendmentWitnessActual.lean:335` specialises at `G34ActualPins.slitComparison`),
with the pin replaced by unit G3's `G34ActualPinsGeo.slitComparisonPinGeo` and unchanged
otherwise. In this file the notation `rootSlit` names the root datum of the geometric pin,
`rootData slitComparisonPinGeo.data` (`= slitComparisonGeo`, `slitComparisonPinGeo_rootData`),
whose local system is unit G1's `prymCohomology` (`slitComparisonGeo_L`).

Route:
- `reference_dual_pinTransfer`: for any slit pin `P` and flat isomorphism `Φ`, the reference dual of
  `pinTransfer P Φ` is the reference dual of `P` after `Φ` at the reference fibre (definitions of
  `pinTransfer`, `dataTransfer`, `transferCompare`, `g34_phi_actual_reference_dual`).
- `g34_actual_reference_dual_geo`: at the geometric pin the reference dual is G1's map
  `Ψ_ref = prymCohomologyMap` at the reference fibre: the previous step at `Φ = Ψ'`, then the D2
  reading `G34ActualReferenceDual.actual_reference_dual_of_heq` at the old datum, fed with
  `slitPrymFlatIso_heq` (`Ψ'` is `Ψ` up to the fibre identification). One fibre only.
- `g34_actual_hdual_geo`: `boundary_monodromy` of the geometric datum is transport on
  `prymCohomology` (unit L4's `transfer_L`, by definition), so both sides are `Ψ_ref` applied after,
  resp. before, transport around `boundary_loop _ j`, and they agree by the flatness half of G1's
  `prymCohomology_iso`, stated at the geometric datum as `prymCohomologyMap_geo_transport`. No
  transport is moved through the defining conjunct of the old datum.

Scope: claimed, Top's `hdual` text at `slitComparisonPinGeo`. Not claimed: the re-pinning of the
final's other conjuncts (unit G5), the meridian value of the transport (unit G2), any statement at
`G34ActualPins.slitComparison`. Assembly instrument: assumes the listed premises; it is not evidence
that they hold.
-/

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Program.G34Native

namespace HodgeLean.Papers.G34.G34ActualHdualGeo

open MarkedReferencePrymEndpoint (boundaryAnchor)
open PrymCohomology (prymCohomology prymCohomologyMap prymCohomology_iso)

local notation "hcoverActual" => MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
local notation "hmonoActual" => MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "walksActual" => printedCommonWindow_hasWalks hcoverActual hmonoActual
local notation "ActualPeriods" =>
  MarkedFullBasePrymTransport.periods hcoverActual hmonoActual walksActual
local notation "rootSlit" =>
  MarkedPhiPoweredTransportSplit.rootData G34ActualPinsGeo.slitComparisonPinGeo.data

set_option maxHeartbeats 400000 in
/-- The reference dual of a slit pin carried along a flat isomorphism `Φ` is the reference dual of
the pin after `Φ` at the reference fibre: the carried comparison is `compare ∘ Φ`, and the
reference, radius, index and lattice mark are copied.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.2 and Appendix A
(the reference dual, checked against source); definitions of `g34_phi_actual_reference_dual`,
`G34ActualPinsGeo.pinTransfer`, `G34ActualPinsGeo.dataTransfer`. -/
theorem reference_dual_pinTransfer (P : G34SlitComparisonPin)
    {L' : d1_LocalSystem (boundary_punctured 17)}
    (Φ : L'.FlatIso (MarkedPhiPoweredTransportSplit.rootData P.data).variation.L)
    (x : L'.fiber (boundaryAnchor (MarkedPhiPoweredTransportSplit.rootData P.data))) :
    g34_phi_actual_reference_dual (G34ActualPinsGeo.pinTransfer P Φ) x =
      g34_phi_actual_reference_dual P
        (Φ.equiv (boundaryAnchor (MarkedPhiPoweredTransportSplit.rootData P.data)) x) :=
  reference_dual_pinTransfer_aux P Φ x

example (P : G34SlitComparisonPin)
    (x : (MarkedPhiPoweredTransportSplit.rootData P.data).variation.L.fiber
      (boundaryAnchor (MarkedPhiPoweredTransportSplit.rootData P.data))) :
    g34_phi_actual_reference_dual (G34ActualPinsGeo.pinTransfer P (d1_LocalSystem.FlatIso.refl _)) x =
      g34_phi_actual_reference_dual P x :=
  reference_dual_pinTransfer P _ x

set_option maxHeartbeats 400000 in
/-- **The reference dual at the geometric pin is G1's map.** At `slitComparisonPinGeo` the reference
dual is `prymCohomologyMap` at the reference fibre (`Ψ_ref`, fibrewise universal coefficients
followed by restriction to the Prym lattice).
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, l.465–469 and Lemma 8.2
(checked against source); `reference_dual_pinTransfer`,
`G34ActualReferenceDual.actual_reference_dual_of_heq` (D2, one fibre),
`G34ActualPinsGeo.slitPrymFlatIso_heq`. -/
theorem g34_actual_reference_dual_geo
    (x : (prymCohomology hcoverActual hmonoActual walksActual).fiber (boundaryAnchor (rootSlit))) :
    g34_phi_actual_reference_dual G34ActualPinsGeo.slitComparisonPinGeo x =
      prymCohomologyMap hcoverActual hmonoActual walksActual (boundaryAnchor (rootSlit)) x :=
  g34_actual_reference_dual_geo_aux x

example : ∀ x : (prymCohomology hcoverActual hmonoActual walksActual).fiber
      (boundaryAnchor (rootSlit)),
    g34_phi_actual_reference_dual G34ActualPinsGeo.slitComparisonPinGeo x =
      prymCohomologyMap hcoverActual hmonoActual walksActual (boundaryAnchor (rootSlit)) x :=
  g34_actual_reference_dual_geo

set_option maxHeartbeats 400000 in
/-- **G1's flatness at the geometric datum.** `prymCohomologyMap` intertwines the transport of the
root datum of `slitComparisonPinGeo` (which is the transport of `prymCohomology`, by unit L4's
`transfer_L`) with the transport of `b2b_dualLocalSystem periods`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, l.465–469 (checked
against source); `PrymCohomology.prymCohomology_iso` (G1), `d1_PolarizedVHS.transfer_L` (L4). -/
theorem prymCohomologyMap_geo_transport {b b' : boundary_punctured 17}
    (γ : Path.Homotopic.Quotient b b') (x : (rootSlit).variation.L.fiber b) :
    prymCohomologyMap hcoverActual hmonoActual walksActual b'
        ((rootSlit).variation.L.transport γ x) =
      (b2b_dualLocalSystem (ActualPeriods)).transport γ
        (prymCohomologyMap hcoverActual hmonoActual walksActual b x) :=
  prymCohomologyMap_geo_transport_aux γ x

example (b : boundary_punctured 17) (x : (rootSlit).variation.L.fiber b) :
    prymCohomologyMap hcoverActual hmonoActual walksActual b
        ((rootSlit).variation.L.transport (Path.Homotopic.Quotient.mk (Path.refl b)) x) =
      (b2b_dualLocalSystem (ActualPeriods)).transport (Path.Homotopic.Quotient.mk (Path.refl b))
        (prymCohomologyMap hcoverActual hmonoActual walksActual b x) :=
  prymCohomologyMap_geo_transport _ x

set_option maxHeartbeats 400000 in
/-- **Unit G4: Top's `hdual` at the geometric slit pin.** The D3 text
(`Assembly/ActualHdual.lean:121`) with
`G34ActualPins.slitComparison` replaced by `G34ActualPinsGeo.slitComparisonPinGeo`: the reference
dual carries the monodromy of the geometric datum around the `j`-th puncture to transport along the
same loop on `b2b_dualLocalSystem periods`. It is the flatness of G1's `Ψ` along the meridian.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 first clause
(l.467–469, the local system of the family) read with §3.2 Lemma 3.3 and §8.1 Lemma 8.2 (checked
against source); `g34_actual_reference_dual_geo`, `prymCohomologyMap_geo_transport`
(G1's flatness, `PrymCohomology.prymCohomology_iso`). -/
theorem g34_actual_hdual_geo :
    ∀ j x, (g34_phi_actual_reference_dual G34ActualPinsGeo.slitComparisonPinGeo)
        (boundary_monodromy (rootSlit).variation (fun _ ↦ (rootSlit).reference) j x) =
      (b2b_dualLocalSystem (ActualPeriods)).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (boundary_loop (fun _ ↦ (rootSlit).reference) j))))
        ((g34_phi_actual_reference_dual G34ActualPinsGeo.slitComparisonPinGeo) x) :=
  g34_actual_hdual_geo_aux

example (x : (rootSlit).variation.L.fiber (boundaryAnchor (rootSlit))) :
    (g34_phi_actual_reference_dual G34ActualPinsGeo.slitComparisonPinGeo)
        (boundary_monodromy (rootSlit).variation (fun _ ↦ (rootSlit).reference) 5 x) =
      (b2b_dualLocalSystem (ActualPeriods)).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (boundary_loop (fun _ ↦ (rootSlit).reference) 5))))
        ((g34_phi_actual_reference_dual G34ActualPinsGeo.slitComparisonPinGeo) x) :=
  g34_actual_hdual_geo 5 x

end HodgeLean.Papers.G34.G34ActualHdualGeo

#print axioms HodgeLean.Papers.G34.G34ActualHdualGeo.reference_dual_pinTransfer
#print axioms HodgeLean.Papers.G34.G34ActualHdualGeo.g34_actual_reference_dual_geo
#print axioms HodgeLean.Papers.G34.G34ActualHdualGeo.prymCohomologyMap_geo_transport
#print axioms HodgeLean.Papers.G34.G34ActualHdualGeo.g34_actual_hdual_geo
