module

public import HodgeLean.Papers.G34.Assembly.JointPeriodLeray
public import HodgeLean.Foundations.Program.G34Native.Assembly.JointPeriodPlane

@[expose] public section

/-!
# The flat plane formula of the joint period at the Leray cells (Leray chain D, unit R6, part 2)

- `plane_unit_of_filtration`: the body of `G34JointPeriodPlane.jointPeriodScaled_plane_unit`
  (`Foundations/Program/G34Native/Assembly/JointPeriodPlane.lean:145–262`), stated for any slit
  pin, any appendix cell pin `p`, any scale `c`, any seed and off-unit marking, and any period map
  respecting the filtration for `gluedMarkScaled p hc seed off`. The pin-specific helpers of that
  file (`refPos`, `unitBasePos`, the segment-transport lemmas, `b60c_F_map_unitCoords`) are copied
  with the slit pin a variable; the generic lemmas of that file (`map_baseChange_*`,
  `b60c_F_map_fibreCast_symm`) are applied, not copied.
- `jointPeriodScaledLeray_plane_unit`: the instance at `G34LerayPinCells.jointAppendixCellsLeray`
  and `G34JointPeriodLeray.jointPeriodScaledLeray` (unit R5), through
  `jointPeriodScaledLeray_filtration`. The eleven old-cell mentions of the copied body
  (`G34ActualPins.slitComparison`, `G34ActualJointMark.jointAppendixCells`,
  `jointPeriodScaled`, `jointRetainedMarkScaled`) are replaced by the slit pin variable and the
  cells `p`, and at the instance by the Leray pin and cells.

The pins rest on F′2's definitional variation clause (`prymSlitData.variation := PrymVHS`), which
stands in for `lem:gm` (G34 v1.5 TeX l.467–474) until chain C supplies `gmFlatIso`.

Scope: claimed, the plane formula at the Leray cells on the unit part. Not claimed: any other
conjunct of `AmendedTopBinders` at the Leray pins, the sheaf clause of `lem:gm` (chain C).
Assembly instrument: assumes the listed premises; it is not evidence that they hold.
-/

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Program.G34Native
open scoped TensorProduct

namespace HodgeLean.Papers.G34.G34JointPeriodLerayPlane

open G34RetainedMarkNonchoice G34PositivePart G34ModelCoordinates G34ModelRetainedMark
open G34JointPeriodPlane (map_baseChange_trans map_baseChange_trans₄ map_baseChange_symm_of_map
  map_baseChange_of_trans_symm map_baseChange_trans_symm_cancel b60c_F_map_fibreCast_symm)
open MarkedReferencePrymEndpoint (boundaryAnchor)
open G34LerayPinCells (jointAppendixCellsLeray)
open G34LerayPin (slitComparisonPinLeray)
open G34JointPeriodLeray (jointPeriodScaledLeray jointPeriodScaledLeray_filtration)

local notation "Win" => (marked_smoothing_domain retainedSmoothingW)
local notation "Base" => (Fin 17 → ℂ)
local notation "Period" => (Fin (4 ^ 2) → ℂ)
set_option hygiene false in
local notation "D" => MarkedPhiPoweredTransportSplit.rootData slitPin.data
set_option hygiene false in
local notation "ref" => boundaryAnchor (MarkedPhiPoweredTransportSplit.rootData slitPin.data)
set_option quotPrecheck false in
local notation "L" => (D).variation.L
local notation "DL" => MarkedPhiPoweredTransportSplit.rootData slitComparisonPinLeray.data
set_option quotPrecheck false in
local notation "LL" => (DL).variation.L

/-! ### The slit pin as a variable -/

section Generic

variable {slitPin : G34SlitComparisonPin} {curvePin : G34CurvePeriodMarkPin slitPin}

variable (slitPin) in
/-- The reference of the slit datum of `slitPin`, as a point of the positive region.
Source: `G34PositivePart.ref_mem_posPart` (copy of `G34JointPeriodPlane.refPos`, pin a variable). -/
def refPosOf : posPart := ⟨ref, ref_mem_posPart⟩

/-- The rescaled point of a retained point of the unit part, as a point of the positive region.
Source: `G34PositivePart.unitBase_mem_posPart` (copy of `G34JointPeriodPlane.unitBasePos`). -/
def unitBasePosOf {t : Win} (hu : UnitPart slitPin t) : posPart :=
  ⟨unitBase hu, unitBase_mem_posPart hu⟩

set_option maxHeartbeats 400000 in
/-- The class of the reversed segment `unitPath hu` is the class of the positive region from the
rescaled point back to the reference.
Source: `e1bor_mk_eq_classIn`, `G34PositivePart.unitPath_mem_posPart` (copy of
`G34JointPeriodPlane.unitPath_symm_class_eq_classIn`). -/
theorem unitPath_symm_class_eq_classIn_of {t : Win} (hu : UnitPart slitPin t) :
    Path.Homotopic.Quotient.mk (unitPath hu).symm =
      d1_LocalSystem.classIn posPart posPart_isSimplyConnected (unitBasePosOf hu)
        (refPosOf slitPin) :=
  e1bor_mk_eq_classIn posPart posPart_isSimplyConnected (unitBase_mem_posPart hu)
    (ref_mem_posPart (slitPin := slitPin)) (unitPath hu).symm
    (fun s ↦ unitPath_mem_posPart hu (unitInterval.symm s))

set_option maxHeartbeats 400000 in
/-- Transport along the reversed segment is the inverse of transport along the segment.
Source: `d1_LocalSystem.d1per_transport_trans`, `d1_LocalSystem.d1per_transport_refl`,
`Path.Homotopic.Quotient.symm_trans` (copy of `G34JointPeriodPlane.transport_unitPath_symm`). -/
theorem transport_unitPath_symm_of {t : Win} (hu : UnitPart slitPin t) :
    (L).transport (Path.Homotopic.Quotient.mk (unitPath hu).symm) =
      ((L).transport (Path.Homotopic.Quotient.mk (unitPath hu))).symm := by
  ext x
  rw [LinearEquiv.eq_symm_apply, ← d1_LocalSystem.d1per_transport_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.symm_trans]
  exact d1_LocalSystem.d1per_transport_refl _ _ x

set_option maxHeartbeats 400000 in
/-- The flat trivialisation over the positive region from the rescaled point to the reference is
the base change of the inverse segment transport.
Source: `unitPath_symm_class_eq_classIn_of`, `transport_unitPath_symm_of` (copy of
`G34JointPeriodPlane.flatTransport_eq_transport_symm`). -/
theorem flatTransport_eq_transport_symm_of {t : Win} (hu : UnitPart slitPin t) :
    ((L).flatTransport posPart posPart_isSimplyConnected (unitBasePosOf hu)
        (refPosOf slitPin)).toLinearMap =
      ((L).transport (Path.Homotopic.Quotient.mk (unitPath hu))).symm.toLinearMap.baseChange ℂ := by
  rw [← transport_unitPath_symm_of hu, unitPath_symm_class_eq_classIn_of hu]
  rfl

set_option maxHeartbeats 400000 in
/-- On the unit part, the unit coordinates of `p` carry the selected Hodge filtration to the flat
transport of `F¹` at the rescaled point, read through the marking of `p`.
Source: `MarkedDiagonalIntegralDataOf.compare_filtration`, `b60c_F_map_fibreCast_symm`,
`flatTransport_eq_transport_symm_of` (copy of `G34JointPeriodPlane.b60c_F_map_unitCoords`). -/
theorem b60c_F_map_unitCoords_of (p : G34PhiAppendixCellPin slitPin curvePin) {t : Win}
    (hu : UnitPart slitPin t) :
    (b60c_F (retainedPrymFibre t)).map ((unitCoords p hu).toLinearMap.baseChange ℂ) =
      (((D).variation.F 1 (unitBase hu)).map
        ((L).flatTransport posPart posPart_isSimplyConnected (unitBasePosOf hu)
          (refPosOf slitPin)).toLinearMap).map
          (p.marking.toLinearMap.baseChange ℂ) := by
  have hc := (D).compare_filtration (unitBase hu) (unitBase_re_pos hu)
  have hcmp := map_baseChange_symm_of_map _ hc
  have hcast := b60c_F_map_fibreCast_symm (unitPoint_eq hu)
  refine (map_baseChange_trans₄ (b60c_F (retainedPrymFibre t)) (fibreCast (unitPoint_eq hu)).symm
    ((D).compare (unitBase hu) (unitBase_re_pos hu)).symm
    ((L).transport (Path.Homotopic.Quotient.mk (unitPath hu))).symm
    p.marking).trans ?_
  rw [hcast, flatTransport_eq_transport_symm_of hu]
  exact congrArg (fun X : Submodule ℂ (ℂ ⊗[ℚ] (L).fiber (unitBase hu)) ↦ (X.map
    (((L).transport (Path.Homotopic.Quotient.mk (unitPath hu))).symm.toLinearMap.baseChange ℂ)).map
      (p.marking.toLinearMap.baseChange ℂ)) hcmp

set_option maxHeartbeats 400000 in
/-- **The plane formula for any period respecting the filtration of a scale-`c` glued marking.**
On the unit part, the graph plane of `P t`, read through `cellsSimilitude c⁻¹ ∘ modelCoords seed`
and the homology identification, is the flat transport of `F¹` from the rescaled point to the
reference over the positive region, read through the marking of `p`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §6, proof of Theorem `thm:transfer`, TeX l.369 (as cited
at `jointPeriodScaled_plane_unit`); body of `G34JointPeriodPlane.jointPeriodScaled_plane_unit`
with the pin, cells, seed, off-unit marking and period variables. -/
theorem plane_unit_of_filtration (p : G34PhiAppendixCellPin slitPin curvePin) {c : ℚ}
    (hc : c ≠ 0) (seed : wtr_Domain 4) (off : G34RetainedPeriodPin.Marking seed)
    {P : Base → Period}
    (hF : G34RetainedPeriodPin.RespectsFiltration (gluedMarkScaled p hc seed off) P)
    {t : Win} (hu : UnitPart slitPin t) :
    (weil_period_F (weil_period_normalization 3 1) (wtr_toMat 4 (P t))).map
      (((modelCoords seed).trans
          ((cellsSimilitudeEquiv (ratCast_ne_zero' hc)).restrictScalars ℚ).symm).toLinearMap.baseChange
            ℂ ∘ₗ
        (weil_period_homologyEquiv 3 1 (by norm_num) seed).toLinearMap) =
      (((D).variation.F 1 (unitBase hu)).map
        ((L).flatTransport posPart posPart_isSimplyConnected (unitBasePosOf hu)
          (refPosOf slitPin)).toLinearMap).map
          (p.marking.toLinearMap.baseChange ℂ) := by
  have hF' : (weil_period_F (weil_period_normalization 3 1) (wtr_toMat 4 (P t))).map
        ((gluedMarkScaled p hc seed off t).toLinearMap.baseChange ℂ ∘ₗ
          (weil_period_homologyEquiv 3 1 (by norm_num) seed).toLinearMap) =
      b60c_F (retainedPrymFibre t) :=
    hF t
  have hm : gluedMarkScaled p hc seed off t = markOf seed (unitCoordsScaled p hc hu) :=
    gluedMarkScaled_of_unit p hc seed off hu
  rw [hm] at hF'
  have h1 := map_baseChange_of_trans_symm (modelCoords seed) (unitCoordsScaled p hc hu)
    ((Submodule.map_comp _ _ _).symm.trans hF')
  refine (Submodule.map_comp _ _ _).trans ?_
  rw [map_baseChange_trans]
  refine (congrArg (fun X ↦ X.map
    (((cellsSimilitudeEquiv (ratCast_ne_zero' hc)).restrictScalars ℚ).symm.toLinearMap.baseChange
      ℂ)) h1).trans ?_
  exact (map_baseChange_trans_symm_cancel _ (unitCoords p hu)
    ((cellsSimilitudeEquiv (ratCast_ne_zero' hc)).restrictScalars ℚ)).trans
      (b60c_F_map_unitCoords_of p hu)

end Generic

/-! ### The instance at the Leray cells -/

set_option maxHeartbeats 400000 in
/-- **The flat plane formula of the joint period at the Leray cells, on the unit part**: the graph
plane of `jointPeriodScaledLeray hq hcells t`, read in the cells coordinates through
`cellsSimilitude q⁻¹ ∘ modelCoords retainedSeed` and the homology identification, is the flat
transport of `F¹` from the rescaled point `t / r` to the reference over the positive region, read
through the marking of `jointAppendixCellsLeray`. The pin rests on F′2's definitional variation
clause, which stands in for `lem:gm` until chain C supplies `gmFlatIso`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 first clause
(l.467–469, checked against source) read with §3.2 Lemma 3.3 and §8.1 Lemma 8.2, and §6, proof of
Theorem `thm:transfer`, l.369 (period map from one marking transported over a simply connected
polydisc); `plane_unit_of_filtration` at `jointPeriodScaledLeray_filtration`. -/
theorem jointPeriodScaledLeray_plane_unit {q : ℚ} (hq : q ≠ 0)
    (hcells : CellsReadsSlitForm jointAppendixCellsLeray q) {t : Win}
    (hu : UnitPart slitComparisonPinLeray t) :
    (weil_period_F (weil_period_normalization 3 1)
        (wtr_toMat 4 (jointPeriodScaledLeray hq hcells t))).map
      (((modelCoords G34ActualPins.retainedSeed).trans
          ((cellsSimilitudeEquiv (ratCast_ne_zero' hq)).restrictScalars ℚ).symm).toLinearMap.baseChange
            ℂ ∘ₗ
        (weil_period_homologyEquiv 3 1 (by norm_num) G34ActualPins.retainedSeed).toLinearMap) =
      (((DL).variation.F 1 (unitBase hu)).map
        ((LL).flatTransport posPart posPart_isSimplyConnected (unitBasePosOf hu)
          (refPosOf slitComparisonPinLeray)).toLinearMap).map
          (jointAppendixCellsLeray.marking.toLinearMap.baseChange ℂ) :=
  plane_unit_of_filtration jointAppendixCellsLeray hq G34ActualPins.retainedSeed
    G34ActualPins.retainedMarking (jointPeriodScaledLeray_filtration hq hcells) hu

end HodgeLean.Papers.G34.G34JointPeriodLerayPlane

#print axioms HodgeLean.Papers.G34.G34JointPeriodLerayPlane.refPosOf
#print axioms HodgeLean.Papers.G34.G34JointPeriodLerayPlane.unitBasePosOf
#print axioms HodgeLean.Papers.G34.G34JointPeriodLerayPlane.unitPath_symm_class_eq_classIn_of
#print axioms HodgeLean.Papers.G34.G34JointPeriodLerayPlane.transport_unitPath_symm_of
#print axioms HodgeLean.Papers.G34.G34JointPeriodLerayPlane.flatTransport_eq_transport_symm_of
#print axioms HodgeLean.Papers.G34.G34JointPeriodLerayPlane.b60c_F_map_unitCoords_of
#print axioms HodgeLean.Papers.G34.G34JointPeriodLerayPlane.plane_unit_of_filtration
#print axioms HodgeLean.Papers.G34.G34JointPeriodLerayPlane.jointPeriodScaledLeray_plane_unit
