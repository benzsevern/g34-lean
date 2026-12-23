module

public import HodgeLean.Papers.G34.Assembly.LerayPinDefs

@[expose] public section

/-!
# The Leray slit pin and `hdual` there (Leray chain D, unit F′3): proofs

One `_aux` body per statement of `LerayPin`, and the fibre reading `prymFlatIsoLeray_heq`.

Route:
- `reference_dual_leray_aux`: `G34ActualHdualGeo.reference_dual_pinTransfer` at
  `Φ = prymFlatIsoLeray`, through the pin-generic `reference_dual_pinTransfer_of_heq` (with the
  reference fibre spelled through `markedRootPlumbingReference`), then F′2's
  `G34PrymSlitDatum.prymSlit_reference_dual` and
  `prymFlatIsoLeray_heq` (one fibre, by `HEq`; no `rfl` across `b2b_vhs .L`).
- `g34_actual_hdual_leray_aux`: the body of `G34ActualHdualGeo.g34_actual_hdual_geo_aux` with
  `reference_dual_leray_aux` in place of `g34_actual_reference_dual_geo_aux` and the flatness half
  of G1's `prymCohomology_iso` in place of `prymCohomologyMap_geo_transport_aux`.

The pin rests on F′2's definitional variation clause, which stands in for `lem:gm`
(G34 v1.5 TeX l.467–474) until chain C supplies `gmFlatIso`.
-/

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Program.G34Native

namespace HodgeLean.Papers.G34.G34LerayPin

open MarkedReferencePrymEndpoint (boundaryAnchor)
open PrymCohomology (prymCohomology prymCohomologyMap prymCohomology_iso)

local notation "hcoverActual" => MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
local notation "hmonoActual" => MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "walksActual" => printedCommonWindow_hasWalks hcoverActual hmonoActual
local notation "ActualPeriods" =>
  MarkedFullBasePrymTransport.periods hcoverActual hmonoActual walksActual
local notation "rootLeray" =>
  MarkedPhiPoweredTransportSplit.rootData slitComparisonPinLeray.data

set_option maxHeartbeats 400000 in
/-- `Ψ_Leray` is G1's map `prymCohomologyMap` on every vector, up to the definitional
identification of fibres `(b2b_vhs …).L = b2b_dualLocalSystem H`.
Source: `d1_LocalSystem.FlatIso.ofEq_apply_heq`; definitions of `prymFlatIsoLeray`,
`G34ActualPinsGeo.prymFlatIso`. -/
theorem prymFlatIsoLeray_heq (b : boundary_punctured 17)
    (y : (prymCohomology hcoverActual hmonoActual walksActual).fiber b) :
    HEq (prymFlatIsoLeray.equiv b y) (prymCohomologyMap hcoverActual hmonoActual walksActual b y) :=
  d1_LocalSystem.FlatIso.ofEq_apply_heq (G34ActualHdual.b2b_vhs_L (ActualPeriods)
      (MarkedFullBasePrymTransport.filtration hcoverActual hmonoActual walksActual)
      (MarkedFullBasePrymTransport.form hcoverActual hmonoActual walksActual)
      actual_t1_polarized_family).symm b
    ((G34ActualPinsGeo.prymFlatIso hcoverActual hmonoActual walksActual).equiv b y)

set_option maxHeartbeats 400000 in
/-- For a slit pin `P` whose reference dual is the identity reading (`hP`) and a flat isomorphism
`Φ` that agrees fibrewise with a map `f` up to the fibre identification (`hΦ`), the reference dual
of `pinTransfer P Φ` is `f` at the reference fibre. Stated for an arbitrary pin, so that no
unification compares two concrete pins argument by argument.
Source: `G34ActualHdualGeo.reference_dual_pinTransfer`. -/
theorem reference_dual_pinTransfer_of_heq (P : G34SlitComparisonPin)
    {L' : d1_LocalSystem (boundary_punctured 17)}
    (Φ : L'.FlatIso (MarkedPhiPoweredTransportSplit.rootData P.data).variation.L)
    (f : ∀ b, L'.fiber b → b2b_dual ((ActualPeriods).fiber b))
    (hP : ∀ y : (MarkedPhiPoweredTransportSplit.rootData P.data).variation.L.fiber
      (boundaryAnchor (MarkedPhiPoweredTransportSplit.rootData P.data)),
      HEq (g34_phi_actual_reference_dual P y) y)
    (hΦ : ∀ b (y : L'.fiber b), HEq (Φ.equiv b y) (f b y))
    (x : L'.fiber (boundaryAnchor (MarkedPhiPoweredTransportSplit.rootData P.data))) :
    g34_phi_actual_reference_dual (G34ActualPinsGeo.pinTransfer P Φ) x =
      f (boundaryAnchor (MarkedPhiPoweredTransportSplit.rootData P.data)) x :=
  (G34ActualHdualGeo.reference_dual_pinTransfer P Φ x).trans
    (eq_of_heq ((hP _).trans (hΦ _ x)))

set_option maxHeartbeats 400000 in
/-- Body of `reference_dual_leray`. -/
theorem reference_dual_leray_aux
    (x : (prymCohomology hcoverActual hmonoActual walksActual).fiber (boundaryAnchor (rootLeray))) :
    g34_phi_actual_reference_dual slitComparisonPinLeray x =
      prymCohomologyMap hcoverActual hmonoActual walksActual (boundaryAnchor (rootLeray)) x := by
  -- The reference fibre is spelled `boundary_cover 17 (fun _ ↦ markedRootPlumbingReference)`, so
  -- that no unification compares the Leray pin with `prymSlitPin` argument by argument.
  have h1 := reference_dual_pinTransfer_of_heq G34PrymSlitDatum.prymSlitPin prymFlatIsoLeray
    (fun b z ↦ prymCohomologyMap hcoverActual hmonoActual walksActual b z)
    G34PrymSlitDatum.prymSlit_reference_dual prymFlatIsoLeray_heq
  have h2 : ∀ y : (prymCohomology hcoverActual hmonoActual walksActual).fiber
      (boundary_cover 17 (fun _ ↦ markedRootPlumbingReference)),
      g34_phi_actual_reference_dual
          (G34ActualPinsGeo.pinTransfer G34PrymSlitDatum.prymSlitPin prymFlatIsoLeray) y =
        prymCohomologyMap hcoverActual hmonoActual walksActual
          (boundary_cover 17 (fun _ ↦ markedRootPlumbingReference)) y :=
    h1
  revert x
  delta slitComparisonPinLeray
  intro x
  exact h2 x

set_option maxHeartbeats 400000 in
/-- Body of `g34_actual_hdual_leray`. -/
theorem g34_actual_hdual_leray_aux :
    ∀ j x, (g34_phi_actual_reference_dual slitComparisonPinLeray)
        (boundary_monodromy (rootLeray).variation (fun _ ↦ (rootLeray).reference) j x) =
      (b2b_dualLocalSystem (ActualPeriods)).transport (FundamentalGroup.toPath
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (boundary_loop (fun _ ↦ (rootLeray).reference) j))))
        ((g34_phi_actual_reference_dual slitComparisonPinLeray) x) := by
  intro j x
  refine (reference_dual_leray_aux _).trans ?_
  refine Eq.trans ?_ (congrArg _ (reference_dual_leray_aux x).symm)
  exact ((prymCohomology_iso hcoverActual hmonoActual walksActual).2
    (Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦ (rootLeray).reference) j)) x).symm

end HodgeLean.Papers.G34.G34LerayPin
