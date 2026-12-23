module

public import HodgeLean.Papers.G34.Assembly.PhiWire
public import HodgeLean.Papers.G34.Assembly.ActualReferenceAt
public import HodgeLean.Foundations.Program.G34Native.Assembly.ActualWinding
public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingUnipotence

@[expose] public section

/-!
# Frame conjunct and unipotence at `pinTransfer prymSlitPin Φ` (PHI-1 wiring unit W2, R3 at `Φ`)

Unit R3 (`ActualFrameLeray.lean`) restated for a variable flat isomorphism `Φ`, at the pins
`PinAt Φ`, `curvePeriodMarksAt Φ`, `appendixCellsAt Φ`,
`jointAppendixCellsAt Φ = canonicalPin (appendixCellsAt Φ)`; bodies unchanged except the
suppliers:

- `g34_actual_frame_antecedent_at Φ`: `g34_phi_reference_rational_return` with
  `G34ActualWinding.g34Winding`, unit W1's `G34PhiWire.g34_phi1_of_chainC Φ` (in place of
  `g34_actual_hdual_leray`) and `g34_actual_hperiod_at Φ`.
- `g34_actual_frame_conclusion_at Φ`: `canonicalPin_frame_compat (appendixCellsAt Φ) j` fed with
  the antecedent.
- `slit_monodromy_sq_zero_at Φ`, `slit_monodromy_isNilpotent_at Φ` (the `hT` binder of G5d at
  `P := PinAt Φ`).

At `Φ := prymFlatIsoLeray` these are R3's Leray statements (checks module
`JointPeriodAtChecks.lean`).

Scope: claimed, these four statements for every flat `Φ`. Not claimed: the frame origin and S2
(unit R4 at `Φ`), the existence of chain C's `gmFlatIso` (unit W3).
Assembly instrument: assumes the listed premises; it is not evidence that they hold.
-/

noncomputable section

open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Program HodgeLean.Foundations.Program.G34Native
open HodgeLean.Foundations.WeilHermitian

namespace HodgeLean.Papers.G34.G34ActualFrameAt

open G34PinCellsAt (curvePeriodMarksAt appendixCellsAt jointAppendixCellsAt)

local notation "PinAt" Φ => G34ActualPinsGeo.pinTransfer G34PrymSlitDatum.prymSlitPin Φ
set_option quotPrecheck false in
local notation "RootAt" Φ =>
  MarkedPhiPoweredTransportSplit.rootData (G34ActualPinsGeo.pinTransfer G34PrymSlitDatum.prymSlitPin Φ).data

variable {L' : d1_LocalSystem (boundary_punctured 17)}
  (Φ : L'.FlatIso (MarkedPhiPoweredTransportSplit.rootData G34PrymSlitDatum.prymSlitPin.data).variation.L)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **Frame antecedent at `PinAt Φ`**: every coordinate monodromy of the root datum of `PinAt Φ`
around its reference acts on the joint marking as `x ↦ x + (−c) • N_j x`, `c` the root plumbing
center order.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 first clause
(l.467–469, checked against source) read with §3.2 Lemma 3.3, §8.1 Lemma 8.2 and Appendix A,
condition (H1) (as cited at `g34_phi_reference_rational_return`); `G34PhiWire.g34_phi1_of_chainC`
(unit W1), `G34ActualReferenceAt.g34_actual_hperiod_at`, `G34ActualWinding.g34Winding_positive`. -/
theorem g34_actual_frame_antecedent_at :
    ∀ j x, (jointAppendixCellsAt Φ).marking
        (boundary_monodromy (RootAt Φ).variation (fun _ ↦ (RootAt Φ).reference) j x) =
      (jointAppendixCellsAt Φ).marking x +
        ((-(markedRootPlumbingCenterOrder : ℤ) : ℤ) : ParabolicK) •
          Matrix.toLin' (g34b_N j) ((jointAppendixCellsAt Φ).marking x) :=
  g34_phi_reference_rational_return (PinAt Φ) (curvePeriodMarksAt Φ)
    (jointAppendixCellsAt Φ) G34ActualWinding.g34Winding G34ActualWinding.g34Winding_positive
    (G34PhiWire.g34_phi1_of_chainC Φ) (G34ActualReferenceAt.g34_actual_hperiod_at Φ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **Frame conclusion at `PinAt Φ`**: for every `j`, the scalar extension of the coordinate
monodromy `T_j` of the root datum of `PinAt Φ` intertwines the left embedding of
`jointAppendixCellsAt Φ` with `1 - M_j`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 first clause
(l.467–469, checked against source) read with §8.1 Lemma 8.2 and Appendix A (the signed local
logarithm on the selected frame); `canonicalPin_frame_compat`, `g34_actual_frame_antecedent_at`. -/
theorem g34_actual_frame_conclusion_at :
    ∀ j : Fin 17,
      (boundary_monodromy (RootAt Φ).variation (fun _ ↦ (RootAt Φ).reference) j).toLinearMap.baseChange
          ℂ ∘ₗ (jointAppendixCellsAt Φ).leftEmbed =
        (jointAppendixCellsAt Φ).leftEmbed ∘ₗ (1 - Matrix.toLin' (g34b_Mlog hp_embed 1
          (fun _ : Fin 17 ↦ markedRootPlumbingCenterOrder) j)) :=
  fun j ↦ G34ActualJointMark.canonicalPin_frame_compat (appendixCellsAt Φ) j
    (g34_actual_frame_antecedent_at Φ j)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **Square-zero local monodromy at `PinAt Φ`**: every coordinate monodromy `T_j` of the root
datum of `PinAt Φ` around its reference satisfies `(T_j − 1)² = 0`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 first clause
(l.467–469, checked against source) read with §8.1 Lemma 8.2 (local monodromy unipotent with
logarithm `ε c_j N_j`) and Appendix A, condition (H1), as cited at
`marked_plumbing_monodromy_sq_zero_of_rational_comparison`; `g34_actual_frame_antecedent_at`. -/
theorem slit_monodromy_sq_zero_at :
    ∀ j : Fin 17,
      ((boundary_monodromy (RootAt Φ).variation (fun _ ↦ (RootAt Φ).reference) j).toLinearMap - 1) ^ 2
        = 0 :=
  marked_plumbing_monodromy_sq_zero_of_rational_comparison (RootAt Φ) (appendixCellsAt Φ).marking
    (fun _ ↦ -(markedRootPlumbingCenterOrder : ℤ)) (g34_actual_frame_antecedent_at Φ)

set_option maxHeartbeats 400000 in
/-- **Unipotent local monodromy at `PinAt Φ`**, typed as the `hT` binder of unit G5d's
`slit_schmid_frames_of_nilpotent` at `P := PinAt Φ`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 first clause
(l.467–469, checked against source) read with §8.1 Lemma 8.2 and Appendix A;
`slit_monodromy_sq_zero_at`. -/
theorem slit_monodromy_isNilpotent_at :
    ∀ j : Fin 17,
      IsNilpotent ((boundary_monodromy (RootAt Φ).variation (fun _ ↦ (RootAt Φ).reference) j).toLinearMap
        - 1) :=
  fun j ↦ ⟨2, slit_monodromy_sq_zero_at Φ j⟩

end HodgeLean.Papers.G34.G34ActualFrameAt

#print axioms HodgeLean.Papers.G34.G34ActualFrameAt.g34_actual_frame_antecedent_at
#print axioms HodgeLean.Papers.G34.G34ActualFrameAt.g34_actual_frame_conclusion_at
#print axioms HodgeLean.Papers.G34.G34ActualFrameAt.slit_monodromy_sq_zero_at
#print axioms HodgeLean.Papers.G34.G34ActualFrameAt.slit_monodromy_isNilpotent_at
