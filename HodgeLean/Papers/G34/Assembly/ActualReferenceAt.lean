module

public import HodgeLean.Papers.G34.Assembly.PinCellsAt
public import HodgeLean.Papers.G34.Assembly.ActualReferenceLeray

@[expose] public section

/-!
# Reference-level conjuncts at `pinTransfer prymSlitPin Φ` (PHI-1 wiring unit W2, R2 at `Φ`)

Unit R2 (`ActualReferenceLeray.lean`) restated for a variable flat isomorphism `Φ`:

- `g34_actual_hperiod_at Φ`: `hperiod_pinTransfer` along `Φ` at R2's choice-free
  `G34ActualReferenceLeray.hperiod_prym` (which does not read the flat isomorphism), i.e. the
  `hperiod` text at `PinAt Φ` with `curvePeriodMarksAt Φ`.
- `g34_hscale_unitGerm_at Φ`: the body of `g34_hscale_unitGerm` with `rfl` for the radius law
  (the carried datum keeps the radius of the root datum of `prymSlitPin`).

At `Φ := prymFlatIsoLeray` these are R2's Leray statements (checks module
`JointPeriodAtChecks.lean`).

Scope: claimed, these two statements for every flat `Φ`. Not claimed: the frame conjunct (unit R3
at `Φ`) or any later unit, the existence of chain C's `gmFlatIso` (unit W3).
Assembly instrument: assumes the listed premises; it is not evidence that they hold.
-/

noncomputable section

open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Program HodgeLean.Foundations.Program.G34Native

namespace HodgeLean.Papers.G34.G34ActualReferenceAt

open MarkedReferenceMeridianGeometry (CompactLift atAnchor)
open G34PrymSlitDatum (prymSlitPin)
open G34LerayPinCells (curvePeriodMarksPrym)
open G34PinCellsAt (curvePeriodMarksAt)

local notation "hcoverActual" => MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
local notation "hmonoActual" => MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "walksActual" => printedCommonWindow_hasWalks hcoverActual hmonoActual
local notation "Periods" =>
  MarkedFullBasePrymTransport.periods hcoverActual hmonoActual walksActual
local notation "Cover" => MarkedCompactTotal.printedCommonWindowFamily hcoverActual hmonoActual
local notation "hCover" => MarkedActualPoweredBraid.actual_printed_configuration_covering
local notation "PinAt" Φ => G34ActualPinsGeo.pinTransfer G34PrymSlitDatum.prymSlitPin Φ
set_option quotPrecheck false in
local notation "RootAt" Φ =>
  MarkedPhiPoweredTransportSplit.rootData (G34ActualPinsGeo.pinTransfer G34PrymSlitDatum.prymSlitPin Φ).data

variable {L' : d1_LocalSystem (boundary_punctured 17)}
  (Φ : L'.FlatIso (MarkedPhiPoweredTransportSplit.rootData G34PrymSlitDatum.prymSlitPin.data).variation.L)

set_option maxHeartbeats 400000 in
/-- **`hperiod` at `PinAt Φ`**: the `hperiod` binder of `g34_phi_reference_rational_return` at
`slitPin := PinAt Φ`, `curvePin := curvePeriodMarksAt Φ`; it is `hperiod_pinTransfer` along `Φ`
at `hperiod_prym`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 first clause
(l.467–469, checked against source) read with §3.2 Lemma 3.3 and §8.1 Lemma 8.2;
`G34ActualReferenceGeo.hperiod_pinTransfer`, `G34ActualReferenceLeray.hperiod_prym`. -/
theorem g34_actual_hperiod_at :
    ∀ (j : Fin 17) (lift : CompactLift Cover hCover j) l,
      (curvePeriodMarksAt Φ).mark
        (atAnchor (RootAt Φ) (PinAt Φ).radius_eq (PinAt Φ).anchor_eq lift).val
        (atAnchor (RootAt Φ) (PinAt Φ).radius_eq (PinAt Φ).anchor_eq lift).property
        ((g34_phi_actual_reference_lattice_mark (PinAt Φ)) l) =
      (g34_phi_actual_reference_lattice_mark (PinAt Φ))
        (((Periods).transport (FundamentalGroup.toPath (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦ (RootAt Φ).reference) j))))).symm l) :=
  G34ActualReferenceGeo.hperiod_pinTransfer prymSlitPin Φ curvePeriodMarksPrym
    G34ActualReferenceLeray.hperiod_prym

set_option maxHeartbeats 400000 in
/-- **`hscale` at `PinAt Φ`**: on the retained slit patch inside the unit germ, dividing by the
radius of the root datum of `PinAt Φ` lands in the punctured unit polydisc (that radius is
`markedRootPlumbingRadius = 1` by definition, for every `Φ`).
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.2 and
Appendix A (the root plumbing radius, as cited at `g34_hscale_unitGerm`); the body of
`g34_hscale_unitGerm`. -/
theorem g34_hscale_unitGerm_at (u : Fin 17 → ℂ)
    (hu : u ∈ (marked_smoothing_domain retainedSmoothingW : Set (Fin 17 → ℂ)) ∩
      (g34UnitGerm : Set (Fin 17 → ℂ))) :
    (fun j ↦ u j / ((RootAt Φ).radius : ℂ)) ∈ boundary_punctured 17 := by
  have hr : (RootAt Φ).radius = markedRootPlumbingRadius := rfl
  rw [hr]
  have hball : ‖u‖ < 1 := mem_ball_zero_iff.mp hu.2
  intro j
  have hre : 0 < (u j).re := hu.1.2 j
  have hnorm : ‖u j‖ < 1 := lt_of_le_of_lt (norm_le_pi_norm u j) hball
  have hne : u j ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hre
    exact lt_irrefl 0 hre
  change 0 < ‖u j / ((markedRootPlumbingRadius : ℝ) : ℂ)‖ ∧
    ‖u j / ((markedRootPlumbingRadius : ℝ) : ℂ)‖ < 1
  rw [show markedRootPlumbingRadius = 1 from rfl, Complex.ofReal_one, div_one]
  exact ⟨norm_pos_iff.mpr hne, hnorm⟩

end HodgeLean.Papers.G34.G34ActualReferenceAt

#print axioms HodgeLean.Papers.G34.G34ActualReferenceAt.g34_actual_hperiod_at
#print axioms HodgeLean.Papers.G34.G34ActualReferenceAt.g34_hscale_unitGerm_at
