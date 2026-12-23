module

public import HodgeLean.Papers.G34.Assembly.JointPeriodAtPlane
public import HodgeLean.Papers.G34.Assembly.JointPeriodLerayAnalytic

@[expose] public section

/-!
# Analyticity of the joint period at `pinTransfer prymSlitPin Φ` (PHI-1 wiring unit W2, R6 at `Φ`)

Unit R6's analyticity (`JointPeriodLerayAnalytic.lean`) restated for a variable flat isomorphism
`Φ`:

- `unitPart_of_unitGerm_at Φ`: every retained point in the unit germ lies in the unit part of
  `PinAt Φ` (its root radius is `markedRootPlumbingRadius = 1` by definition, for every `Φ`).
- `jointPeriodScaledAt_analytic Φ`: the pin-generic
  `G34JointPeriodLerayAnalytic.analytic_of_filtration` (its slit pin is a variable) at
  `jointAppendixCellsAt Φ`, `jointPeriodScaledAt_filtration Φ` and `unitPart_of_unitGerm_at Φ`;
  the binder `han` of `AmendedTopBinders`.

At `Φ := prymFlatIsoLeray` these are R6's Leray statements (checks module
`JointPeriodAtChecks.lean`).

Scope: claimed, these statements for every flat `Φ`. Not claimed: the existence of chain C's
`gmFlatIso` (unit W3).
Assembly instrument: assumes the listed premises; it is not evidence that they hold.
-/

noncomputable section

open Set Filter Topology Manifold
open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Program.G34Native

namespace HodgeLean.Papers.G34.G34JointPeriodAtAnalytic

open G34RetainedMarkNonchoice G34PositivePart
open G34JointPeriodLerayAnalytic (analytic_of_filtration)
open G34PinCellsAt (jointAppendixCellsAt)
open G34JointPeriodAt (jointPeriodScaledAt jointPeriodScaledAt_filtration)

local notation "Base" => (Fin 17 → ℂ)
local notation "Win" => (marked_smoothing_domain retainedSmoothingW)
local notation "SlitPatch" => (marked_smoothing_domain retainedSmoothingW : Set Base)
local notation "PinAt" Φ => G34ActualPinsGeo.pinTransfer G34PrymSlitDatum.prymSlitPin Φ
set_option quotPrecheck false in
local notation "RootAt" Φ =>
  MarkedPhiPoweredTransportSplit.rootData (G34ActualPinsGeo.pinTransfer G34PrymSlitDatum.prymSlitPin Φ).data

variable {L' : d1_LocalSystem (boundary_punctured 17)}
  (Φ : L'.FlatIso (MarkedPhiPoweredTransportSplit.rootData G34PrymSlitDatum.prymSlitPin.data).variation.L)

set_option maxHeartbeats 400000 in
/-- At `PinAt Φ`, every retained point in the unit germ lies in the unit part: the radius of the
root datum is `markedRootPlumbingRadius = 1`, for every `Φ`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 first clause
(l.467–469, checked against source) read with §8.1 Lemma 8.2 and Appendix A (the root plumbing
radius, as cited at `g34_hscale_unitGerm`); same body as
`G34ActualReferenceAt.g34_hscale_unitGerm_at`. -/
theorem unitPart_of_unitGerm_at (t : Win) (ht : t.val ∈ (g34UnitGerm : Set Base)) :
    UnitPart (PinAt Φ) t := by
  have hr : (RootAt Φ).radius = markedRootPlumbingRadius := rfl
  show (fun j ↦ t.val j / ((RootAt Φ).radius : ℂ)) ∈ boundary_punctured 17
  rw [hr]
  have hball : ‖t.val‖ < 1 := mem_ball_zero_iff.mp ht
  intro j
  have hre : 0 < (t.val j).re := t.2.2 j
  have hnorm : ‖t.val j‖ < 1 := lt_of_le_of_lt (norm_le_pi_norm t.val j) hball
  have hne : t.val j ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hre
    exact lt_irrefl 0 hre
  change 0 < ‖t.val j / ((markedRootPlumbingRadius : ℝ) : ℂ)‖ ∧
    ‖t.val j / ((markedRootPlumbingRadius : ℝ) : ℂ)‖ < 1
  rw [show markedRootPlumbingRadius = 1 from rfl, Complex.ofReal_one, div_one]
  exact ⟨norm_pos_iff.mpr hne, hnorm⟩

set_option maxHeartbeats 400000 in
/-- **The joint period at `jointAppendixCellsAt Φ` is analytic on `SlitPatch ∩ g34UnitGerm`**:
the binder `han` of `g34_actual_theoremA_of_premises` at
`period := jointPeriodScaledAt Φ hq hcells` and `germ := g34UnitGerm`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 first clause
(l.467–469, checked against source) read with §3.2 Lemma 3.3 and §8.1 Lemma 8.2, and §6, proof of
Theorem `thm:transfer`, l.369 (the period map is holomorphic, built from one marking transported
over a simply connected polydisc); `G34JointPeriodLerayAnalytic.analytic_of_filtration` at
`jointPeriodScaledAt_filtration` and `unitPart_of_unitGerm_at`. -/
theorem jointPeriodScaledAt_analytic {q : ℚ} (hq : q ≠ 0)
    (hcells : CellsReadsSlitForm (jointAppendixCellsAt Φ) q) :
    AnalyticOnNhd ℂ (jointPeriodScaledAt Φ hq hcells) (SlitPatch ∩ (g34UnitGerm : Set Base)) :=
  analytic_of_filtration (jointAppendixCellsAt Φ) hq G34ActualPins.retainedMarking
    (jointPeriodScaledAt_filtration Φ hq hcells) (unitPart_of_unitGerm_at Φ)

end HodgeLean.Papers.G34.G34JointPeriodAtAnalytic

#print axioms HodgeLean.Papers.G34.G34JointPeriodAtAnalytic.unitPart_of_unitGerm_at
#print axioms HodgeLean.Papers.G34.G34JointPeriodAtAnalytic.jointPeriodScaledAt_analytic
