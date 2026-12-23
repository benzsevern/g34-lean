module

public import HodgeLean.Papers.G34.Assembly.ActualReferenceGeo
public import HodgeLean.Papers.G34.Assembly.ActualHdualGeo
public import HodgeLean.Foundations.Program.G34Native.Assembly.ActualWinding
public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingUnipotence

@[expose] public section

/-!
# Frame conjunct and unipotence at the geometric slit pin (Leray chain S, unit G5c)

Every statement is at the geometric data (`slitComparisonPinGeo`, `curvePeriodMarksGeo`,
`appendixCellsGeo`, `jointAppendixCellsGeo = canonicalPin appendixCellsGeo`), and every proof is one
application of a generic theorem:

- `g34_actual_frame_antecedent_geo`: the rational return of the joint marking,
  `g34_phi_reference_rational_return` at the geometric pins with `G34ActualWinding.g34Winding`,
  unit G4's `g34_actual_hdual_geo` and unit G5b's `g34_actual_hperiod_geo`.
- `g34_actual_frame_conclusion_geo`: the scalar-extension frame compatibility of
  `jointAppendixCellsGeo`, `canonicalPin_frame_compat appendixCellsGeo j` fed with the antecedent.
- `slit_monodromy_sq_zero_geo`: square-zero local monodromy of the geometric root datum,
  `marked_plumbing_monodromy_sq_zero_of_rational_comparison` at the marking of `appendixCellsGeo`
  (the marking of `jointAppendixCellsGeo`, by definition of `canonicalPin`) fed with the
  antecedent; and `slit_monodromy_isNilpotent_geo`, typed as the `hT` binder of G5d.

Scope: these four statements at the geometric pins. No transport is moved through the old slit pin,
and no proof here names it. Not claimed: the Schmid and eigen frames (unit G5d) or any later unit.
Assembly instrument: assumes the listed premises.
-/

noncomputable section

open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Program HodgeLean.Foundations.Program.G34Native
open HodgeLean.Foundations.WeilHermitian

namespace HodgeLean.Papers.G34.G34ActualFrameGeo

open G34ActualPinsGeo G34ActualPinsGeoCells

local notation "rootGeo" => MarkedPhiPoweredTransportSplit.rootData slitComparisonPinGeo.data

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **Frame antecedent at the geometric pins**: every coordinate monodromy of the geometric root
datum around its reference acts on the joint marking as `x ↦ x + (−c) • N_j x`, `c` the root
plumbing center order.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.2 and Appendix A,
condition (H1) (as cited at `g34_phi_reference_rational_return`); `g34_actual_hdual_geo` (unit G4),
`g34_actual_hperiod_geo` (unit G5b), `G34ActualWinding.g34Winding_positive`. -/
theorem g34_actual_frame_antecedent_geo :
    ∀ j x, jointAppendixCellsGeo.marking
        (boundary_monodromy (rootGeo).variation (fun _ ↦ (rootGeo).reference) j x) =
      jointAppendixCellsGeo.marking x +
        ((-(markedRootPlumbingCenterOrder : ℤ) : ℤ) : ParabolicK) •
          Matrix.toLin' (g34b_N j) (jointAppendixCellsGeo.marking x) :=
  g34_phi_reference_rational_return slitComparisonPinGeo curvePeriodMarksGeo jointAppendixCellsGeo
    G34ActualWinding.g34Winding G34ActualWinding.g34Winding_positive
    G34ActualHdualGeo.g34_actual_hdual_geo G34ActualReferenceGeo.g34_actual_hperiod_geo

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **Frame conclusion at the geometric pins**: for every `j`, the scalar extension of the
coordinate monodromy `T_j` of the geometric root datum intertwines the left embedding of
`jointAppendixCellsGeo` with `1 - M_j`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.2 and Appendix A
(the signed local logarithm on the selected frame); `canonicalPin_frame_compat`,
`g34_actual_frame_antecedent_geo`. -/
theorem g34_actual_frame_conclusion_geo :
    ∀ j : Fin 17,
      (boundary_monodromy (rootGeo).variation (fun _ ↦ (rootGeo).reference) j).toLinearMap.baseChange
          ℂ ∘ₗ jointAppendixCellsGeo.leftEmbed =
        jointAppendixCellsGeo.leftEmbed ∘ₗ (1 - Matrix.toLin' (g34b_Mlog hp_embed 1
          (fun _ : Fin 17 ↦ markedRootPlumbingCenterOrder) j)) :=
  fun j ↦ G34ActualJointMark.canonicalPin_frame_compat appendixCellsGeo j
    (g34_actual_frame_antecedent_geo j)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- **Square-zero local monodromy at the geometric slit pin**: every coordinate monodromy `T_j` of
the geometric root datum around its reference satisfies `(T_j − 1)² = 0`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.2 (local
monodromy unipotent with logarithm `ε c_j N_j`) and Appendix A, condition (H1), as cited at
`marked_plumbing_monodromy_sq_zero_of_rational_comparison`; `g34_actual_frame_antecedent_geo`. -/
theorem slit_monodromy_sq_zero_geo :
    ∀ j : Fin 17,
      ((boundary_monodromy (rootGeo).variation (fun _ ↦ (rootGeo).reference) j).toLinearMap - 1) ^ 2
        = 0 :=
  marked_plumbing_monodromy_sq_zero_of_rational_comparison (rootGeo) appendixCellsGeo.marking
    (fun _ ↦ -(markedRootPlumbingCenterOrder : ℤ)) g34_actual_frame_antecedent_geo

set_option maxHeartbeats 400000 in
/-- **Unipotent local monodromy at the geometric slit pin**, typed as the `hT` binder of unit G5d's
`slit_schmid_frames_of_nilpotent` at `P := slitComparisonPinGeo`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.2 and Appendix A;
`slit_monodromy_sq_zero_geo`. -/
theorem slit_monodromy_isNilpotent_geo :
    ∀ j : Fin 17,
      IsNilpotent ((boundary_monodromy (rootGeo).variation (fun _ ↦ (rootGeo).reference) j).toLinearMap
        - 1) :=
  fun j ↦ ⟨2, slit_monodromy_sq_zero_geo j⟩

end HodgeLean.Papers.G34.G34ActualFrameGeo

#print axioms HodgeLean.Papers.G34.G34ActualFrameGeo.g34_actual_frame_antecedent_geo
#print axioms HodgeLean.Papers.G34.G34ActualFrameGeo.g34_actual_frame_conclusion_geo
#print axioms HodgeLean.Papers.G34.G34ActualFrameGeo.slit_monodromy_sq_zero_geo
#print axioms HodgeLean.Papers.G34.G34ActualFrameGeo.slit_monodromy_isNilpotent_geo
