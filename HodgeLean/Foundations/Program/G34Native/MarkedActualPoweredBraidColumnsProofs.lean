module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedActualPoweredBraid

import HodgeLean.Foundations.Program.G34Native.MarkedReferenceBraidReadout
import all HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymCoordinatesDefs

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open scoped TensorProduct

namespace HodgeLean.Foundations.Program.G34Native.MarkedActualPoweredBraidColumns

open MarkedFullBasePrymTransport (periods filtration form integralAssembly)
open MarkedPrintedUnitSlit (point select)
open MarkedActualDiagonal (actualD)
open MarkedPhiPoweredTransportSplit (rootData)
open MarkedReferencePrymEndpoint (boundaryAnchor)
open MarkedFullBaseGlobalSheet (referenceParameter)

local notation "hcover" => MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
local notation "hmono" => MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "walks" => printedCommonWindow_hasWalks hcover hmono
local notation "Prym" => markedPrintedGeometricPrymFamily.toPrymFamily

open MarkedReferenceMeridianGeometry (CompactLift atAnchor)
open MarkedReferencePrymEndpoint (comparison index marked_reference_prym_based_match)
open MarkedReferencePrymMotion (transport)
open MarkedCompactTotal (printedCommonWindowFamily)
open HodgeLean.Foundations.Library.Hurwitz
open scoped Matrix

local notation "F" => printedCommonWindowFamily hcover hmono

open MarkedActualPoweredBraid (actual_printed_configuration_covering)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem compact_lift_powered_braid_in_selected_frame_aux
    (D : MarkedDiagonalIntegralData
      (markedRootPlumbingChart markedRootPlumbingExponent)
      (markedRootPlumbingSelector markedRootPlumbingExponent))
    (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter) :
    let D₀ := D
    let coord := markedReferencePrymRationalCoordinates ∘
      comparison D₀ (marked_reference_prym_based_match D₀)
    let β := markedPhiReferenceTorusBraid (fun _ ↦ D₀.reference)
      markedRootPlumbingExponent false
    let loop := fun j : Fin 17 ↦ FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦ D₀.reference) j))
    ∃ R : FundamentalGroup _ (marked_plumbing_configuration marked_plumbing_basepoint) →*
        Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ParabolicK,
      (∀ (j : Fin 17) (E : CompactLift F actual_printed_configuration_covering j) y,
        let A := atAnchor D₀ hr href E
        coord (transport (a := index D₀) (b := index D₀) A.val A.property y) =
          Matrix.toLin' (R (β (loop j))⁻¹) (coord y)) ∧
      (∀ j, R (β (loop j))⁻¹ =
        1 + (-(markedRootPlumbingCenterOrder : ParabolicK)) • g34b_N j) := by
  let hm := marked_reference_prym_based_match D
  let cells := markedReferenceAppendixCellFamily
  have ha := MarkedReferenceAppendixCells.appendix_cells_attachments cells
  obtain ⟨R, hR⟩ := MarkedReferenceBraidReadout.marked_plumbing_appendix_braid_representation
  obtain ⟨ρ, u, hu, hpush⟩ :=
    MarkedReferenceBraidReadout.marked_reference_point_push_readout hcover hmono
      actual_printed_configuration_covering D hm hr href cells ha.1 ha.2.1 ha.2.2
  have hlocal := MarkedReferenceBraidReadout.local_of_positive D R hR
  exact ⟨R, MarkedReferenceBraidReadout.marked_reference_braid_of_point_push_coordinates
    (cells.coordinatesOf ha.1 ha.2.1 ha.2.2) D hm markedRootPlumbingExponent false R hr href
    F actual_printed_configuration_covering hlocal ρ u hu hpush, hlocal⟩

#print axioms compact_lift_powered_braid_in_selected_frame_aux

end HodgeLean.Foundations.Program.G34Native.MarkedActualPoweredBraidColumns
