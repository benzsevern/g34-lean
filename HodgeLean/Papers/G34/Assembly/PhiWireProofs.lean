module

public import HodgeLean.Papers.G34.Assembly.LerayPinProofs

@[expose] public section

/-!
# PHI-1 wiring unit W1: Top's `hdual` at `pinTransfer prymSlitPin Φ` (proofs)

One `_aux` body for `G34PhiWire.g34_phi1_of_chainC`, plus the flat isomorphism `toDual Φ` it
reads (`Φ` followed by the generic identification `G34ActualHdual.b2b_vhs_L`).

Route: (a) `G34LerayPin.reference_dual_pinTransfer_of_heq` with F′2's
`G34PrymSlitDatum.prymSlit_reference_dual` reads the reference dual of `PinAt Φ` as `toDual Φ` at
the reference fibre; (b) the monodromy of `RootAt Φ` is transport on `L'` (definition of
`pinTransfer`); (c) the flatness of `toDual Φ` moves it to transport on
`b2b_dualLocalSystem ActualPeriods`. This is `G34LerayPin.g34_actual_hdual_leray_aux` with
`prymCohomology_iso` replaced by `(toDual Φ).flat`.
-/

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Program.G34Native

namespace HodgeLean.Papers.G34.G34PhiWire

open MarkedReferencePrymEndpoint (boundaryAnchor)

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
/-- A flat isomorphism into the local system of F′2's datum, read into
`b2b_dualLocalSystem ActualPeriods` through the generic identification
`G34ActualHdual.b2b_vhs_L` (no `rfl` across `b2b_vhs .L`).
Source: `d1_LocalSystem.FlatIso.trans`, `d1_LocalSystem.FlatIso.ofEq`,
`G34ActualHdual.b2b_vhs_L`. -/
def toDual {L' : d1_LocalSystem (boundary_punctured 17)}
    (Φ : L'.FlatIso (MarkedPhiPoweredTransportSplit.rootData G34PrymSlitDatum.prymSlitPin.data).variation.L) :
    L'.FlatIso (b2b_dualLocalSystem (ActualPeriods)) :=
  Φ.trans (d1_LocalSystem.FlatIso.ofEq (G34ActualHdual.b2b_vhs_L (ActualPeriods)
    (MarkedFullBasePrymTransport.filtration hcoverActual hmonoActual walksActual)
    (MarkedFullBasePrymTransport.form hcoverActual hmonoActual walksActual)
    actual_t1_polarized_family))

set_option maxHeartbeats 400000 in
/-- `toDual Φ` is `Φ` on every vector, up to the identification of fibres.
Source: `d1_LocalSystem.FlatIso.ofEq_apply_heq`; the definition of `toDual`. -/
theorem toDual_heq {L' : d1_LocalSystem (boundary_punctured 17)}
    (Φ : L'.FlatIso (MarkedPhiPoweredTransportSplit.rootData G34PrymSlitDatum.prymSlitPin.data).variation.L)
    (b : boundary_punctured 17) (y : L'.fiber b) :
    HEq (Φ.equiv b y) ((toDual Φ).equiv b y) :=
  (d1_LocalSystem.FlatIso.ofEq_apply_heq (G34ActualHdual.b2b_vhs_L (ActualPeriods)
    (MarkedFullBasePrymTransport.filtration hcoverActual hmonoActual walksActual)
    (MarkedFullBasePrymTransport.form hcoverActual hmonoActual walksActual)
    actual_t1_polarized_family) b (Φ.equiv b y)).symm

set_option maxHeartbeats 400000 in
/-- The reference dual at `PinAt Φ` is `toDual Φ` at the reference fibre.
Source: `G34LerayPin.reference_dual_pinTransfer_of_heq`,
`G34PrymSlitDatum.prymSlit_reference_dual`, `toDual_heq`. -/
theorem reference_dual_at {L' : d1_LocalSystem (boundary_punctured 17)}
    (Φ : L'.FlatIso (MarkedPhiPoweredTransportSplit.rootData G34PrymSlitDatum.prymSlitPin.data).variation.L)
    (x : L'.fiber (boundaryAnchor (MarkedPhiPoweredTransportSplit.rootData G34PrymSlitDatum.prymSlitPin.data))) :
    g34_phi_actual_reference_dual (PinAt Φ) x =
      (toDual Φ).equiv
        (boundaryAnchor (MarkedPhiPoweredTransportSplit.rootData G34PrymSlitDatum.prymSlitPin.data)) x :=
  G34LerayPin.reference_dual_pinTransfer_of_heq G34PrymSlitDatum.prymSlitPin Φ
    (fun b z ↦ (toDual Φ).equiv b z) G34PrymSlitDatum.prymSlit_reference_dual (toDual_heq Φ) x

set_option maxHeartbeats 400000 in
/-- Body of `g34_phi1_of_chainC`. -/
theorem g34_phi1_of_chainC_aux {L' : d1_LocalSystem (boundary_punctured 17)}
    (Φ : L'.FlatIso (MarkedPhiPoweredTransportSplit.rootData G34PrymSlitDatum.prymSlitPin.data).variation.L) :
    ∀ j x, (g34_phi_actual_reference_dual (PinAt Φ))
        (boundary_monodromy (RootAt Φ).variation (fun _ ↦ (RootAt Φ).reference) j x) =
      (b2b_dualLocalSystem (ActualPeriods)).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (boundary_loop (fun _ ↦ (RootAt Φ).reference) j))))
        ((g34_phi_actual_reference_dual (PinAt Φ)) x) := by
  intro j x
  refine (reference_dual_at Φ _).trans ?_
  refine Eq.trans ?_ (congrArg _ (reference_dual_at Φ x).symm)
  exact ((toDual Φ).flat
    (Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦ (RootAt Φ).reference) j)) x).symm

end HodgeLean.Papers.G34.G34PhiWire
