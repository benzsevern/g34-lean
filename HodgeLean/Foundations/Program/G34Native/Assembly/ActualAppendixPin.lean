module

public import HodgeLean.Foundations.Program.G34Native.Assembly.ActualPins
public import HodgeLean.Foundations.Program.G34Native.MarkedActualPoweredBraidColumns
public import HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymMeridian

/-! # An instance of the Appendix A cell pin at the chosen slit and curve pins

`G34PhiAppendixCellPin` is a premise of `g34_actual_theoremA_of_premises` and the Top entry
points. This file builds one instance at `G34ActualPins.slitComparison` and
`G34ActualPins.curvePeriodMarks` from the earlier route: the cells
`markedReferenceAppendixCellFamily`, the left mark `marked_root_limit_left_mark`, and the
endpoint comparison `MarkedReferencePrymEndpoint.comparison` along
`marked_reference_prym_based_match` (the comparison inside
`MarkedReferencePrymMeridian.marking`). Each law has its own lemma.
Assembly instrument: assumes the listed premises; it is not evidence that they hold. -/

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.WeilHermitian

namespace HodgeLean.Foundations.Program.G34Native.G34ActualAppendixPin

open MarkedReferencePrymEndpoint (boundaryAnchor index comparison marked_reference_prym_based_match)
open MarkedReferenceMeridianGeometry (CompactLift atAnchor)
open MarkedReferencePrymMotion (transport)
open G34ActualPins (slitComparison curvePeriodMarks)

local notation "SD" => MarkedPhiPoweredTransportSplit.rootData slitComparison.data
local notation "Prym" => markedPrintedGeometricPrymFamily.toPrymFamily
set_option quotPrecheck false in
local notation "BasePrym" => (Prym).fiber printedCoverBase
local notation "Cover" => MarkedCompactTotal.printedCommonWindowFamily
  MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
  MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "hCover" => MarkedActualPoweredBraid.actual_printed_configuration_covering

/-- The endpoint comparison of the earlier route at the chosen slit datum: rational
characters pulled back along the compact endpoint lift of `marked_reference_prym_based_match`.
Source: `MarkedReferencePrymEndpoint.comparison` and `MarkedReferencePrymMeridian.marking`. -/
def endpointComparison : HQ ((Prym).fiber (index SD)).X 1 ≃ₗ[ℚ] HQ (BasePrym).X 1 :=
  comparison SD (marked_reference_prym_based_match SD)

set_option maxHeartbeats 400000 in
/-- The endpoint comparison carries the quadratic action of the selected fibre to that of the
base fibre.
Source: `MarkedReferencePrymMotion.transport_quadratic`. -/
theorem endpointComparison_quadratic (x : HQ ((Prym).fiber (index SD)).X 1) :
    endpointComparison (((Prym).fiber (index SD)).W.J x) =
      (BasePrym).W.J (endpointComparison x) :=
  MarkedReferencePrymMotion.transport_quadratic
    (MarkedReferencePrymEndpoint.endpointLift SD (marked_reference_prym_based_match SD)).val
    (MarkedReferencePrymEndpoint.endpointLift SD (marked_reference_prym_based_match SD)).property.2 x

set_option maxHeartbeats 400000 in
/-- The rational Appendix A coordinates read through `markedReferenceAppendixCellFamily` are the
earlier `markedReferencePrymRationalCoordinates`.
Source: the definitions of `markedReferencePrymRationalCoordinates` and
`markedReferencePrymParabolicCoordinates`. -/
theorem cell_coordinates_eq (v : HQ (BasePrym).X 1) :
    let ha := MarkedReferenceAppendixCells.appendix_cells_attachments markedReferenceAppendixCellFamily
    let action := WithJ.equiv ⟨(BasePrym).W.J, (BasePrym).W.J_sq⟩
    markedReferenceAppendixCellFamily.coordinatesOf ha.1 ha.2.1 ha.2.2 (action.symm v) =
      markedReferencePrymRationalCoordinates v := rfl

set_option maxHeartbeats 400000 in
/-- The inverse cell coordinates agree with the inverse of `markedReferencePrymRationalCoordinates`.
Source: the definition of `markedReferencePrymRationalCoordinates`. -/
theorem cell_coordinates_symm_eq (w : (Fin 4 ⊕ Fin 4) → ParabolicK) :
    let ha := MarkedReferenceAppendixCells.appendix_cells_attachments markedReferenceAppendixCellFamily
    let action := WithJ.equiv ⟨(BasePrym).W.J, (BasePrym).W.J_sq⟩
    action ((markedReferenceAppendixCellFamily.coordinatesOf ha.1 ha.2.1 ha.2.2).symm w) =
      markedReferencePrymRationalCoordinates.symm w := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
/-- The compact-column law at the chosen pins: the inverse compact lift at the anchor acts on
each basis column of the Appendix A frame by the signed local matrix.
Source: `MarkedActualPoweredBraidColumns.compact_lift_column_in_selected_frame` and
`G34ActualPins.characterTransport_factorMark`. -/
theorem compactColumns_chosen (j : Fin 17) (lift : CompactLift Cover hCover j)
    (i : Fin 4 ⊕ Fin 4) :
    let ha := MarkedReferenceAppendixCells.appendix_cells_attachments markedReferenceAppendixCellFamily
    let Q := markedReferenceAppendixCellFamily.coordinatesOf ha.1 ha.2.1 ha.2.2
    let action := WithJ.equiv ⟨(BasePrym).W.J, (BasePrym).W.J_sq⟩
    let A := atAnchor SD slitComparison.radius_eq slitComparison.anchor_eq lift
    Q (action.symm (endpointComparison
      (G34CurvePeriodMarkPin.characterTransport (curvePeriodMarks.mark A.val A.property)
        (endpointComparison.symm (action (Q.symm (Pi.basisFun ParabolicK (Fin 4 ⊕ Fin 4) i))))))) =
      (1 + (-(markedRootPlumbingCenterOrder : ParabolicK)) • g34b_N j).mulVec
        (Pi.basisFun ParabolicK (Fin 4 ⊕ Fin 4) i) := by
  have h := MarkedActualPoweredBraidColumns.compact_lift_column_in_selected_frame SD
    slitComparison.radius_eq slitComparison.anchor_eq j i lift
  rw [Matrix.toLin'_apply] at h
  exact h

set_option maxHeartbeats 400000 in
/-- The Appendix A cell pin at the chosen slit and curve pins, read from the earlier route.
Source: G34 v1.5, §8.1, Lemma 8.2 and Appendix A (checked against source);
`endpointComparison_quadratic` and `compactColumns_chosen`. -/
def appendixCells : G34PhiAppendixCellPin slitComparison curvePeriodMarks where
  cells := markedReferenceAppendixCellFamily
  leftMark := marked_root_limit_left_mark SD
  endpointComparison := endpointComparison
  endpointQuadratic := endpointComparison_quadratic
  compactColumns := compactColumns_chosen

theorem appendixCells_cells : appendixCells.cells = markedReferenceAppendixCellFamily := rfl

theorem appendixCells_leftMark : appendixCells.leftMark = marked_root_limit_left_mark SD := rfl

theorem appendixCells_endpointComparison :
    appendixCells.endpointComparison = comparison SD (marked_reference_prym_based_match SD) := rfl

set_option maxHeartbeats 400000 in
/-- The marking of the chosen pin is the earlier `MarkedReferencePrymMeridian.marking`.
Source: the definitions of `G34PhiAppendixCellPin.marking` and
`MarkedReferencePrymMeridian.marking`. -/
theorem appendixCells_marking :
    appendixCells.marking = MarkedReferencePrymMeridian.marking SD (marked_reference_prym_based_match SD) :=
  rfl

/-- The appendix-pin premise of `g34_actual_theoremA_of_premises` is satisfiable at the chosen
slit and curve pins.
Source: `appendixCells`. -/
theorem appendixPin_nonempty : Nonempty (G34PhiAppendixCellPin slitComparison curvePeriodMarks) :=
  ⟨appendixCells⟩

#print axioms endpointComparison_quadratic
#print axioms compactColumns_chosen
#print axioms appendixCells
#print axioms appendixCells_marking
#print axioms appendixPin_nonempty

end HodgeLean.Foundations.Program.G34Native.G34ActualAppendixPin
