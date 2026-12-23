module

public import HodgeLean.Papers.G34.Assembly.ActualPinsGeo

@[expose] public section

/-!
# Top's `hdual` at the geometric slit pin (Leray chain S, unit G4): proofs

One `_aux` body per statement of `ActualHdualGeo`. The public wrappers are in `ActualHdualGeo`.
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
/-- Body of `reference_dual_pinTransfer`. -/
theorem reference_dual_pinTransfer_aux (P : G34SlitComparisonPin)
    {L' : d1_LocalSystem (boundary_punctured 17)}
    (Φ : L'.FlatIso (MarkedPhiPoweredTransportSplit.rootData P.data).variation.L)
    (x : L'.fiber (boundaryAnchor (MarkedPhiPoweredTransportSplit.rootData P.data))) :
    g34_phi_actual_reference_dual (G34ActualPinsGeo.pinTransfer P Φ) x =
      g34_phi_actual_reference_dual P
        (Φ.equiv (boundaryAnchor (MarkedPhiPoweredTransportSplit.rootData P.data)) x) := by
  have hk : MarkedReferencePrymEndpoint.index
      (MarkedPhiPoweredTransportSplit.rootData (G34ActualPinsGeo.pinTransfer P Φ).data) =
      MarkedReferencePrymEndpoint.index (MarkedPhiPoweredTransportSplit.rootData P.data) := rfl
  have hm : HEq (g34_phi_actual_reference_lattice_mark (G34ActualPinsGeo.pinTransfer P Φ))
      (g34_phi_actual_reference_lattice_mark P) :=
    (G34ActualReferenceDual.reference_lattice_mark_heq (G34ActualPinsGeo.pinTransfer P Φ)).trans
      (G34ActualReferenceDual.reference_lattice_mark_heq P).symm
  have hz : HEq ((MarkedPhiPoweredTransportSplit.rootData (G34ActualPinsGeo.pinTransfer P Φ).data).compare
        (boundaryAnchor (MarkedPhiPoweredTransportSplit.rootData (G34ActualPinsGeo.pinTransfer P Φ).data))
        (MarkedPhiPoweredTransportSplit.rootData (G34ActualPinsGeo.pinTransfer P Φ).data).reference_pos x)
      ((MarkedPhiPoweredTransportSplit.rootData P.data).compare
        (boundaryAnchor (MarkedPhiPoweredTransportSplit.rootData P.data))
        (MarkedPhiPoweredTransportSplit.rootData P.data).reference_pos
        (Φ.equiv (boundaryAnchor (MarkedPhiPoweredTransportSplit.rootData P.data)) x)) :=
    HEq.rfl
  unfold g34_phi_actual_reference_dual
  simp only [LinearEquiv.trans_apply]
  exact G34ActualReferenceDual.precompose_h1_heq hk _ _ hm _ _ hz

set_option maxHeartbeats 400000 in
/-- Body of `g34_actual_reference_dual_geo`. -/
theorem g34_actual_reference_dual_geo_aux
    (x : (prymCohomology hcoverActual hmonoActual walksActual).fiber (boundaryAnchor (rootSlit))) :
    g34_phi_actual_reference_dual G34ActualPinsGeo.slitComparisonPinGeo x =
      prymCohomologyMap hcoverActual hmonoActual walksActual (boundaryAnchor (rootSlit)) x := by
  refine (reference_dual_pinTransfer_aux G34ActualPins.slitComparison
    G34ActualPinsGeo.slitPrymFlatIso x).trans ?_
  exact G34ActualReferenceDual.actual_reference_dual_of_heq _ _
    (G34ActualPinsGeo.slitPrymFlatIso_heq _ x)

set_option maxHeartbeats 400000 in
/-- Body of `prymCohomologyMap_geo_transport`. -/
theorem prymCohomologyMap_geo_transport_aux {b b' : boundary_punctured 17}
    (γ : Path.Homotopic.Quotient b b') (x : (rootSlit).variation.L.fiber b) :
    prymCohomologyMap hcoverActual hmonoActual walksActual b'
        ((rootSlit).variation.L.transport γ x) =
      (b2b_dualLocalSystem (ActualPeriods)).transport γ
        (prymCohomologyMap hcoverActual hmonoActual walksActual b x) :=
  ((prymCohomology_iso hcoverActual hmonoActual walksActual).2 γ x).symm

set_option maxHeartbeats 400000 in
/-- Body of `g34_actual_hdual_geo`. -/
theorem g34_actual_hdual_geo_aux :
    ∀ j x, (g34_phi_actual_reference_dual G34ActualPinsGeo.slitComparisonPinGeo)
        (boundary_monodromy (rootSlit).variation (fun _ ↦ (rootSlit).reference) j x) =
      (b2b_dualLocalSystem (ActualPeriods)).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (boundary_loop (fun _ ↦ (rootSlit).reference) j))))
        ((g34_phi_actual_reference_dual G34ActualPinsGeo.slitComparisonPinGeo) x) := by
  intro j x
  refine (g34_actual_reference_dual_geo_aux _).trans ?_
  refine Eq.trans ?_ (congrArg _ (g34_actual_reference_dual_geo_aux x).symm)
  exact prymCohomologyMap_geo_transport_aux
    (Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦ (rootSlit).reference) j)) x

end HodgeLean.Papers.G34.G34ActualHdualGeo
