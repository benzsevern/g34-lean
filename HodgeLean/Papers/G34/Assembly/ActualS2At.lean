module

public import HodgeLean.Papers.G34.Assembly.ActualS2AtProofs

@[expose] public section

/-!
# S2 at `pinTransfer prymSlitPin Φ` (PHI-1 wiring unit W2, R4 part 2 at `Φ`)

- `g34_actual_S2_at Φ`: the statement of `G34ActualS2Leray.g34_actual_S2_leray` at a variable flat
  isomorphism `Φ` (pins `PinAt Φ`, `curvePeriodMarksAt Φ`, `jointAppendixCellsAt Φ`, the germ
  `g34UnitGerm` with `g34_hscale_unitGerm_at Φ`). No hypotheses beyond `Φ`.

At `Φ := prymFlatIsoLeray` it is R4's Leray statement (checks module `TopOfOpenAtChecks.lean`).

Scope: claimed, this statement for every flat `Φ`. Not claimed: the existence of chain C's
`gmFlatIso` (unit W3).
Assembly instrument: assumes the listed premises; it is not evidence that they hold.
-/

noncomputable section

open Filter Topology Set
open HodgeLean.Foundations.Program HodgeLean.Foundations.Program.G34Native

namespace HodgeLean.Papers.G34.G34ActualS2At

local notation "Base" => (Fin 17 → ℂ)
local notation "Period" => (Fin (4 ^ 2) → ℂ)
local notation "V" => (marked_smoothing_domain retainedSmoothingW : Set Base)
local notation "PinAt" Φ => G34ActualPinsGeo.pinTransfer G34PrymSlitDatum.prymSlitPin Φ

variable {L' : d1_LocalSystem (boundary_punctured 17)}
  (Φ : L'.FlatIso (MarkedPhiPoweredTransportSplit.rootData G34PrymSlitDatum.prymSlitPin.data).variation.L)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **S2 at `PinAt Φ`** (at `pinTransfer prymSlitPin Φ`): for every
`limitPeriod` meeting the §2.2 plane equation `VhsPlaneEq` at `PinAt Φ`, `curvePeriodMarksAt Φ`,
`jointAppendixCellsAt Φ` and the unit germ, `limitPeriod − K_u` agrees near `0` on `V ∩ germ`
with a function analytic at `0`. No hypotheses beyond the flat isomorphism `Φ`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.2, Proposition 8.5 (checked
against source), read with §8.1 Lemma 8.1 first clause (l.467–469, checked against source), §3.2
Lemma 3.3 and §8.1 Lemma 8.2; text and body of `G34ActualS2Leray.g34_actual_S2_leray` at
`PinAt Φ`; `frame_origin_eq_limit_at`, `G34ActualSlitFramesAnyPin.slit_eigen_frames_of_nilpotent`,
`paperGraph_coord_analytic_of_frames`, `G34PlaneCompletionActual.limitPullback_eq_paperGraph`. -/
theorem g34_actual_S2_at :
    ∀ limitPeriod : Base → Period,
      G34PlaneCompletionActual.VhsPlaneEq (PinAt Φ) (G34PinCellsAt.curvePeriodMarksAt Φ)
        (G34PinCellsAt.jointAppendixCellsAt Φ) g34UnitGerm
        (G34ActualReferenceAt.g34_hscale_unitGerm_at Φ) limitPeriod →
        ∃ g : Base → Period, AnalyticAt ℂ g 0 ∧
          (∀ᶠ u in 𝓝 0, u ∈ V ∩ (g34UnitGerm : Set Base) →
            g u = limitPeriod u - G34PlaneWitnessTop.ofMatL (G34PlaneCompletionActual.shearMat u)) :=
  g34_actual_S2_at_aux Φ

end HodgeLean.Papers.G34.G34ActualS2At

#print axioms HodgeLean.Papers.G34.G34ActualS2At.g34_actual_S2_at_aux
#print axioms HodgeLean.Papers.G34.G34ActualS2At.g34_actual_S2_at
