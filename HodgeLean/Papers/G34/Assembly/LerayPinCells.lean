module

public import HodgeLean.Papers.G34.Assembly.LerayPin
public import HodgeLean.Papers.G34.Assembly.ActualPinsGeoCells
public import HodgeLean.Foundations.Program.G34Native.Assembly.ActualPins
public import HodgeLean.Foundations.Program.G34Native.MarkedActualPoweredBraidColumns
public import HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymMeridian

@[expose] public section

/-!
# Curve and appendix pins at the choice-free and Leray slit pins (Leray chain D, unit R1)

- `curvePeriodMarksPrym`: the curve period marks `factorMark` over the choice-free slit pin
  `G34PrymSlitDatum.prymSlitPin` (unit F′2), with the operator law `factorMark_operator`.
- `appendixCellsPrym`: the Appendix A cell pin over `prymSlitPin` and `curvePeriodMarksPrym`,
  with the cells `markedReferenceAppendixCellFamily`, the left mark `marked_root_limit_left_mark`
  and the endpoint comparison along `marked_reference_prym_based_match`, all at the root datum of
  `prymSlitPin`; the compact-column law is `compact_lift_column_in_selected_frame` there, whose
  radius and anchor laws hold by `rfl`.
- `curvePeriodMarksLeray`, `appendixCellsLeray`: both carried to the Leray slit pin
  `G34LerayPin.slitComparisonPinLeray` (unit F′3) by unit G5a's `curvePinTransfer` and
  `appendixPinTransfer` along `prymFlatIsoLeray`; `jointAppendixCellsLeray` is
  `canonicalPin appendixCellsLeray`.

The pins rest on F′2's definitional variation clause (`prymSlitData.variation := PrymVHS`), which
stands in for `lem:gm` (G34 v1.5 TeX l.467–474) until chain C supplies `gmFlatIso`.

Scope: claimed, these definitions and their laws at the actual family. Not claimed: any conjunct
of `AmendedTopBinders` at the Leray pins (units R2–R7, G5h′, G5i′), the sheaf clause of `lem:gm`
(chain C).
Assembly instrument: assumes the listed premises; it is not evidence that they hold.
-/

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Program.G34Native
open HodgeLean.Foundations.WeilHermitian

namespace HodgeLean.Papers.G34.G34LerayPinCells

open MarkedReferencePrymEndpoint (boundaryAnchor index comparison marked_reference_prym_based_match)
open MarkedReferenceMeridianGeometry (CompactLift atAnchor)
open MarkedReferencePrymMotion (factorMark)
open G34PrymSlitDatum (prymSlitPin)
open G34LerayPin (slitComparisonPinLeray prymFlatIsoLeray)

local notation "SDPrym" => MarkedPhiPoweredTransportSplit.rootData prymSlitPin.data
local notation "Prym" => markedPrintedGeometricPrymFamily.toPrymFamily
set_option quotPrecheck false in
local notation "BasePrym" => (Prym).fiber printedCoverBase
local notation "Cover" => MarkedCompactTotal.printedCommonWindowFamily
  MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
  MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "hCover" => MarkedActualPoweredBraid.actual_printed_configuration_covering

set_option maxHeartbeats 400000 in
/-- **The curve period marks at the choice-free slit pin**: the factor marks `factorMark` with the
operator law `factorMark_operator`. The pin rests on F′2's definitional variation clause, which
stands in for `lem:gm` until chain C supplies `gmFlatIso`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 first clause
(l.467–469, checked against source) read with §3.2 Lemma 3.3 and §8.1 Lemma 8.2;
`G34ActualPins.factorMark_operator`, `G34PrymSlitDatum.prymSlitPin`. -/
def curvePeriodMarksPrym : G34CurvePeriodMarkPin prymSlitPin where
  mark e he := factorMark e he
  mark_operator e he l := G34ActualPins.factorMark_operator e he l

/-- The endpoint comparison at the root datum of `prymSlitPin`: rational characters pulled back
along the compact endpoint lift of `marked_reference_prym_based_match`. The pin rests on F′2's
definitional variation clause, which stands in for `lem:gm` until chain C supplies `gmFlatIso`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 first clause
(l.467–469, checked against source) read with §8.1 Lemma 8.2 and Appendix A;
`MarkedReferencePrymEndpoint.comparison`, `MarkedReferencePrymMeridian.marking`. -/
def endpointComparisonPrym : HQ ((Prym).fiber (index SDPrym)).X 1 ≃ₗ[ℚ] HQ (BasePrym).X 1 :=
  comparison SDPrym (marked_reference_prym_based_match SDPrym)

set_option maxHeartbeats 400000 in
/-- The endpoint comparison at `prymSlitPin` carries the quadratic action of the selected fibre to
that of the base fibre.
Source: `MarkedReferencePrymMotion.transport_quadratic`. -/
theorem endpointComparisonPrym_quadratic (x : HQ ((Prym).fiber (index SDPrym)).X 1) :
    endpointComparisonPrym (((Prym).fiber (index SDPrym)).W.J x) =
      (BasePrym).W.J (endpointComparisonPrym x) :=
  MarkedReferencePrymMotion.transport_quadratic
    (MarkedReferencePrymEndpoint.endpointLift SDPrym (marked_reference_prym_based_match SDPrym)).val
    (MarkedReferencePrymEndpoint.endpointLift SDPrym
      (marked_reference_prym_based_match SDPrym)).property.2 x

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- The compact-column law at `prymSlitPin` and `curvePeriodMarksPrym`: the inverse compact lift at
the anchor acts on each basis column of the Appendix A frame by the signed local matrix.
Source: `MarkedActualPoweredBraidColumns.compact_lift_column_in_selected_frame` (radius and anchor
laws by `rfl`). -/
theorem compactColumnsPrym (j : Fin 17) (lift : CompactLift Cover hCover j)
    (i : Fin 4 ⊕ Fin 4) :
    let ha := MarkedReferenceAppendixCells.appendix_cells_attachments markedReferenceAppendixCellFamily
    let Q := markedReferenceAppendixCellFamily.coordinatesOf ha.1 ha.2.1 ha.2.2
    let action := WithJ.equiv ⟨(BasePrym).W.J, (BasePrym).W.J_sq⟩
    let A := atAnchor SDPrym prymSlitPin.radius_eq prymSlitPin.anchor_eq lift
    Q (action.symm (endpointComparisonPrym
      (G34CurvePeriodMarkPin.characterTransport (curvePeriodMarksPrym.mark A.val A.property)
        (endpointComparisonPrym.symm (action (Q.symm (Pi.basisFun ParabolicK (Fin 4 ⊕ Fin 4) i))))))) =
      (1 + (-(markedRootPlumbingCenterOrder : ParabolicK)) • g34b_N j).mulVec
        (Pi.basisFun ParabolicK (Fin 4 ⊕ Fin 4) i) := by
  have h := MarkedActualPoweredBraidColumns.compact_lift_column_in_selected_frame SDPrym
    rfl rfl j i lift
  rw [Matrix.toLin'_apply] at h
  exact h

set_option maxHeartbeats 400000 in
/-- **The Appendix A cell pin at the choice-free slit pin**: cells
`markedReferenceAppendixCellFamily`, left mark `marked_root_limit_left_mark`, endpoint comparison
along `marked_reference_prym_based_match`, all at the root datum of `prymSlitPin`. The pin rests on
F′2's definitional variation clause, which stands in for `lem:gm` until chain C supplies
`gmFlatIso`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 first clause
(l.467–469, checked against source) read with §3.2 Lemma 3.3, §8.1 Lemma 8.2 and Appendix A;
`endpointComparisonPrym_quadratic`, `compactColumnsPrym`. -/
def appendixCellsPrym : G34PhiAppendixCellPin prymSlitPin curvePeriodMarksPrym where
  cells := markedReferenceAppendixCellFamily
  leftMark := marked_root_limit_left_mark SDPrym
  endpointComparison := endpointComparisonPrym
  endpointQuadratic := endpointComparisonPrym_quadratic
  compactColumns := compactColumnsPrym

set_option maxHeartbeats 400000 in
/-- **The curve period marks at the Leray slit pin**: `curvePeriodMarksPrym` carried along
`prymFlatIsoLeray`. The pin rests on F′2's definitional variation clause, which stands in for
`lem:gm` until chain C supplies `gmFlatIso`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 first clause
(l.467–469, checked against source) read with §3.2 Lemma 3.3 and §8.1 Lemma 8.2;
`G34ActualPinsGeoCells.curvePinTransfer`, `G34LerayPin.prymFlatIsoLeray`. -/
def curvePeriodMarksLeray : G34CurvePeriodMarkPin slitComparisonPinLeray :=
  G34ActualPinsGeoCells.curvePinTransfer prymSlitPin prymFlatIsoLeray curvePeriodMarksPrym

set_option maxHeartbeats 400000 in
/-- **The appendix cells at the Leray slit pin**: `appendixCellsPrym` carried along
`prymFlatIsoLeray`. The pin rests on F′2's definitional variation clause, which stands in for
`lem:gm` until chain C supplies `gmFlatIso`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 first clause
(l.467–469, checked against source) read with §3.2 Lemma 3.3, §8.1 Lemma 8.2 and Appendix A;
`G34ActualPinsGeoCells.appendixPinTransfer`, `G34LerayPin.prymFlatIsoLeray`. -/
def appendixCellsLeray : G34PhiAppendixCellPin slitComparisonPinLeray curvePeriodMarksLeray :=
  G34ActualPinsGeoCells.appendixPinTransfer prymSlitPin prymFlatIsoLeray curvePeriodMarksPrym
    appendixCellsPrym

set_option maxHeartbeats 400000 in
/-- **The joint appendix cells at the Leray slit pin**: `appendixCellsLeray` with its left mark read
from its own marking. The pin rests on F′2's definitional variation clause, which stands in for
`lem:gm` until chain C supplies `gmFlatIso`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 first clause
(l.467–469, checked against source) read with §8.1 Lemma 8.2 and Appendix A;
`G34ActualJointMark.canonicalPin`, `appendixCellsLeray`. -/
def jointAppendixCellsLeray : G34PhiAppendixCellPin slitComparisonPinLeray curvePeriodMarksLeray :=
  G34ActualJointMark.canonicalPin appendixCellsLeray

/-! ### Laws read from the definitions -/

/-- The curve marks at the Leray pin are the factor marks.
Source: definitions of `curvePeriodMarksLeray`, `curvePinTransfer`, `curvePeriodMarksPrym`. -/
theorem curvePeriodMarksLeray_mark
    (e : ((markedPrintedGeometricPrymFamily).cover (index SDPrym)).C ≃ₜ
      ((markedPrintedGeometricPrymFamily).cover (index SDPrym)).C)
    (he : ∀ (g : PrintedReflectionGroup) x, e (g • x) = g • e x) :
    curvePeriodMarksLeray.mark e he = factorMark e he :=
  rfl

set_option maxHeartbeats 400000 in
/-- The marking of the appendix cells at `prymSlitPin` is `MarkedReferencePrymMeridian.marking` at
its root datum.
Source: definitions of `G34PhiAppendixCellPin.marking` and `MarkedReferencePrymMeridian.marking`. -/
theorem appendixCellsPrym_marking :
    appendixCellsPrym.marking =
      MarkedReferencePrymMeridian.marking SDPrym (marked_reference_prym_based_match SDPrym) :=
  rfl

set_option maxHeartbeats 400000 in
/-- The marking of the joint appendix cells at the Leray pin is `Ψ_Leray` at the anchor followed by
the marking of `appendixCellsPrym`.
Source: `G34ActualJointMark.canonicalPin_marking`, `G34ActualPinsGeoCells.appendixPinTransfer_marking`. -/
theorem jointAppendixCellsLeray_marking :
    jointAppendixCellsLeray.marking =
      (prymFlatIsoLeray.equiv (boundaryAnchor SDPrym)).trans appendixCellsPrym.marking :=
  (G34ActualJointMark.canonicalPin_marking appendixCellsLeray).trans
    (G34ActualPinsGeoCells.appendixPinTransfer_marking prymSlitPin prymFlatIsoLeray
      curvePeriodMarksPrym appendixCellsPrym)

set_option maxHeartbeats 400000 in
/-- The joint appendix cells at the Leray pin have the cells `markedReferenceAppendixCellFamily`.
Source: `G34ActualJointMark.canonicalPin_cells`, `G34ActualPinsGeoCells.appendixPinTransfer_cells`. -/
theorem jointAppendixCellsLeray_cells :
    jointAppendixCellsLeray.cells = markedReferenceAppendixCellFamily :=
  (G34ActualJointMark.canonicalPin_cells appendixCellsLeray).trans
    (G34ActualPinsGeoCells.appendixPinTransfer_cells prymSlitPin prymFlatIsoLeray
      curvePeriodMarksPrym appendixCellsPrym)

end HodgeLean.Papers.G34.G34LerayPinCells

#print axioms HodgeLean.Papers.G34.G34LerayPinCells.curvePeriodMarksPrym
#print axioms HodgeLean.Papers.G34.G34LerayPinCells.endpointComparisonPrym
#print axioms HodgeLean.Papers.G34.G34LerayPinCells.endpointComparisonPrym_quadratic
#print axioms HodgeLean.Papers.G34.G34LerayPinCells.compactColumnsPrym
#print axioms HodgeLean.Papers.G34.G34LerayPinCells.appendixCellsPrym
#print axioms HodgeLean.Papers.G34.G34LerayPinCells.curvePeriodMarksLeray
#print axioms HodgeLean.Papers.G34.G34LerayPinCells.appendixCellsLeray
#print axioms HodgeLean.Papers.G34.G34LerayPinCells.jointAppendixCellsLeray
#print axioms HodgeLean.Papers.G34.G34LerayPinCells.curvePeriodMarksLeray_mark
#print axioms HodgeLean.Papers.G34.G34LerayPinCells.appendixCellsPrym_marking
#print axioms HodgeLean.Papers.G34.G34LerayPinCells.jointAppendixCellsLeray_marking
#print axioms HodgeLean.Papers.G34.G34LerayPinCells.jointAppendixCellsLeray_cells
