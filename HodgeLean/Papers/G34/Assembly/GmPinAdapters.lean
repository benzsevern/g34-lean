module

public import HodgeLean.Papers.G34.Assembly.LerayPinDefs

@[expose] public section

/-!
# PHI-1 wiring unit W3: the adapters that do not read `gmFlatIso` (A1, A4, A6)

PAPER: weil-qsqrt3-v1.5.tex §8.1, Lemma 8.1 `lem:gm` (l.467–473) and Theorem A (l.77–79).

The adapters whose statements do not mention `gmFlatIso`. They are kept
apart from `GmPin` (which imports unit C19 and through it unit C17's proof) so that they and
their checks reach main on their own:

* A1 `prymSlitPin_rootData_L`: the local system of F′2's datum is the local system of the Prym
  period VHS, by definition (`rfl`). So `gmFlatIso` (typed into the former) and
  `prymFlatIsoLeray` (built into the latter) have one target, and `pinTransfer prymSlitPin`
  accepts `gmFlatIso` with no cast.
* A4 `boundaryPunctured_locallyPathConnected`: the `LocallyPathConnectedSpace` instance of the base
  `boundary_punctured 17`, named once as a theorem (to be used with `attribute [local instance]`).
  No type of W1–W3 reads it: unit C19's `gmLocalSystem` is `d1_LocalSystem.ofLocallyConstant`, which
  needs only `TopologicalSpace`.
* A6 `slitComparisonPinLeray_eq_pinAt`: the Leray pin is `pinTransfer prymSlitPin prymFlatIsoLeray`,
  by definition (`rfl`).
* `identityText_pinTransfer`: the hdual text with the identity in place of `boundary_monodromy`
  holds at `pinTransfer prymSlitPin Φ₁` exactly when it holds at `pinTransfer prymSlitPin Φ₂` (one
  direction stated; the other is the same lemma with `Φ₁`, `Φ₂` swapped). It carries the falsifier of
  unit W1 at the Leray pin to every flat `Φ`, chain C's included (checks modules).

The adapters reading `gmFlatIso` (A2, A3, A5) are in `GmPin`.
Assembly instrument: assumes the listed premises; it is not evidence that they hold.
-/

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Program.G34Native

namespace HodgeLean.Papers.G34.G34GmPin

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
/-- **Adapter A1.** The local system of F′2's datum `prymSlitPin.data` is the local system of the
Prym period VHS: `rootData` copies `variation`, and `prymSlitData.variation` is that VHS.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 `lem:gm` (i),
l.467–469 (checked against source); the definitions of `MarkedPhiPoweredTransportSplit.rootData`
and `G34PrymSlitDatum.prymSlitData`. -/
theorem prymSlitPin_rootData_L :
    (MarkedPhiPoweredTransportSplit.rootData G34PrymSlitDatum.prymSlitPin.data).variation.L =
      (b2b_vhs (Fin 17 → ℂ) (ActualPeriods)
        (MarkedFullBasePrymTransport.filtration hcoverActual hmonoActual walksActual)
        (MarkedFullBasePrymTransport.form hcoverActual hmonoActual walksActual)
        actual_t1_polarized_family).L :=
  rfl

/-- **Adapter A4.** The base `boundary_punctured 17` is locally path connected, as an open subset
of `Fin 17 → ℂ`. Named once; enable it with `attribute [local instance]` where a supplier asks for
it (no statement of W1–W3 does).
Source: Mathlib `IsOpen.locallyPathConnectedSpace` (an open subset of a locally path connected
space); the local `letI` of `MarkedCompactTotalProofs.lean:117`. -/
theorem boundaryPunctured_locallyPathConnected : LocallyPathConnectedSpace (boundary_punctured 17) :=
  (boundary_punctured 17).isOpen.locallyPathConnectedSpace

set_option maxHeartbeats 400000 in
/-- **Adapter A6.** The Leray pin is F′2's pin carried along `prymFlatIsoLeray`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 `lem:gm` (i),
l.467–469 (checked against source); the definition of `G34LerayPin.slitComparisonPinLeray`. -/
theorem slitComparisonPinLeray_eq_pinAt :
    G34LerayPin.slitComparisonPinLeray =
      G34ActualPinsGeo.pinTransfer G34PrymSlitDatum.prymSlitPin G34LerayPin.prymFlatIsoLeray :=
  rfl

set_option maxHeartbeats 400000 in
/-- **The identity text moves between carried pins.** If, at `pinTransfer prymSlitPin Φ₁`, the
reference dual is fixed by transport along the `j`-th meridian on `b2b_dualLocalSystem periods`,
then so it is at `pinTransfer prymSlitPin Φ₂`: both reference duals are linear equivalences onto the
same dual fibre (the reference is copied by `pinTransfer`), so the text says that this transport is
the identity, whatever `Φ` is.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 `lem:gm` (i),
l.467–469 (checked against source); the definitions of `G34ActualPinsGeo.dataTransfer` and
`g34_phi_actual_reference_dual` (a linear equivalence). -/
theorem identityText_pinTransfer {L₁ L₂ : d1_LocalSystem (boundary_punctured 17)}
    (Φ₁ : L₁.FlatIso (MarkedPhiPoweredTransportSplit.rootData G34PrymSlitDatum.prymSlitPin.data).variation.L)
    (Φ₂ : L₂.FlatIso (MarkedPhiPoweredTransportSplit.rootData G34PrymSlitDatum.prymSlitPin.data).variation.L)
    (j : Fin 17)
    (h : ∀ x : (RootAt Φ₁).variation.L.fiber (boundaryAnchor (RootAt Φ₁)),
      (g34_phi_actual_reference_dual (PinAt Φ₁)) x =
        (b2b_dualLocalSystem (ActualPeriods)).transport (FundamentalGroup.toPath
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
            (boundary_loop (fun _ ↦ (RootAt Φ₁).reference) j))))
          ((g34_phi_actual_reference_dual (PinAt Φ₁)) x)) :
    ∀ x : (RootAt Φ₂).variation.L.fiber (boundaryAnchor (RootAt Φ₂)),
      (g34_phi_actual_reference_dual (PinAt Φ₂)) x =
        (b2b_dualLocalSystem (ActualPeriods)).transport (FundamentalGroup.toPath
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
            (boundary_loop (fun _ ↦ (RootAt Φ₂).reference) j))))
          ((g34_phi_actual_reference_dual (PinAt Φ₂)) x) := by
  intro x
  have hs := (g34_phi_actual_reference_dual (PinAt Φ₁)).surjective
    ((g34_phi_actual_reference_dual (PinAt Φ₂)) x)
  obtain ⟨y, hy⟩ := hs
  have hx := h y
  rw [hy] at hx
  exact hx

end HodgeLean.Papers.G34.G34GmPin

#print axioms HodgeLean.Papers.G34.G34GmPin.prymSlitPin_rootData_L
#print axioms HodgeLean.Papers.G34.G34GmPin.boundaryPunctured_locallyPathConnected
#print axioms HodgeLean.Papers.G34.G34GmPin.slitComparisonPinLeray_eq_pinAt
#print axioms HodgeLean.Papers.G34.G34GmPin.identityText_pinTransfer
