module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedActualDiagonalDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedPhiPoweredTransportSplitDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedCompactTotalCovering

import HodgeLean.Foundations.Program.G34Native.MarkedReferenceBraidReadoutChecks
import all HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymCoordinatesDefs

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open scoped TensorProduct

namespace HodgeLean.Foundations.Program.G34Native.MarkedActualPoweredBraid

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

/-- The punctured configuration projection of the actual printed common-window family.
Source: `MarkedCompactTotal.puncturedConfigurationMap_isCoveringMap_of_compact_total`. -/
theorem actual_printed_configuration_covering :
    IsCoveringMap (puncturedConfigurationMap F) :=
  MarkedCompactTotal.puncturedConfigurationMap_isCoveringMap_of_compact_total F
    (Homeomorph.refl MarkedCompactTotal.Total) (fun _ ↦ rfl) hcover

#print axioms actual_printed_configuration_covering

private theorem toLin_basisFun_column
    (M : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ParabolicK)
    (i : Fin 4 ⊕ Fin 4) :
    Matrix.toLin' M (Pi.basisFun ParabolicK _ i) = fun k ↦ M k i :=
  calc
    Matrix.toLin' M (Pi.basisFun ParabolicK _ i) = M.col i := by
      rw [Matrix.toLin'_apply, Pi.basisFun_apply, Matrix.mulVec_single_one]
    _ = fun k ↦ M k i := funext (Matrix.col_apply M i)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem compact_lift_generator_two_column_in_selected_frame_aux
    (D : MarkedDiagonalIntegralData
      (markedRootPlumbingChart markedRootPlumbingExponent)
      (markedRootPlumbingSelector markedRootPlumbingExponent))
    (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter)
    (E : CompactLift F actual_printed_configuration_covering 2) :
    let coord := markedReferencePrymRationalCoordinates ∘
      comparison D (marked_reference_prym_based_match D)
    let y := (comparison D (marked_reference_prym_based_match D)).symm
      (markedReferencePrymRationalCoordinates.symm (Pi.basisFun ParabolicK _ (Sum.inr 1)))
    let A := atAnchor D hr href E
    coord (transport (a := index D) (b := index D) A.val A.property y) =
      Matrix.toLin' (1 + (-(markedRootPlumbingCenterOrder : ParabolicK)) • g34b_N 2)
        (Pi.basisFun ParabolicK _ (Sum.inr 1)) := by
  let cmp := comparison D (marked_reference_prym_based_match D)
  let A := atAnchor D hr href E
  let readColumn (v : (Fin 4 ⊕ Fin 4) → ParabolicK) :=
    markedReferencePrymRationalCoordinates (cmp
      (transport (a := index D) (b := index D) A.val A.property
        (cmp.symm (markedReferencePrymRationalCoordinates.symm v))))
  let cells := markedReferenceAppendixCellFamily
  have ha := MarkedReferenceAppendixCells.appendix_cells_attachments cells
  let M : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ParabolicK :=
    1 + (-(markedRootPlumbingCenterOrder : ParabolicK)) • g34b_N 2
  have hb : Pi.basisFun ParabolicK (Fin 4 ⊕ Fin 4) (Sum.inr 1) =
      Pi.single (Sum.inr 1) 1 := Pi.basisFun_apply _ _ _
  have hcol : readColumn (Pi.single (Sum.inr 1) 1) = fun k ↦ M k (Sum.inr 1) :=
    MarkedReferenceBraidReadout.compact_lift_generator_two_b6_column D hr href hcover hmono
      actual_printed_configuration_covering cells ha.1 ha.2.1 ha.2.2 E
  change readColumn (Pi.basisFun ParabolicK _ (Sum.inr 1)) =
    Matrix.toLin' M (Pi.basisFun ParabolicK _ (Sum.inr 1))
  exact (congrArg readColumn hb).trans (hcol.trans (toLin_basisFun_column M (Sum.inr 1)).symm)

#print axioms compact_lift_generator_two_column_in_selected_frame_aux

set_option maxHeartbeats 400000 in
/-- Specialize the compact-lift readout to the chosen explicit Appendix A cell family.
Both the input basis vector and the output use its scalar-restricted coordinates.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for Q(√−3), v1.5, §8.1, Lemmas 8.1 and 8.2, and Appendix A (checked against source). -/
theorem actualD_powered_braid_generator_two_column_aux
    (hT1_12 : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) (periods hcover hmono walks)
      (filtration hcover hmono walks) (form hcover hmono walks))
    (hT3 : ∀ (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) x y,
      let k := select (point b hb)
      let compare := (integralAssembly hcover hmono walks hT1_12).choose b hb
      (b2b_vhs (Fin 17 → ℂ) (periods hcover hmono walks)
        (filtration hcover hmono walks) (form hcover hmono walks) hT1_12).Q b x y =
        polarizationForm (torusCohomology_cupProductOf ((Prym).fiber k).X)
          ((Prym).nondegenerate k) (compare x) (compare y))
    (hr : (rootData (actualD hT1_12 hT3)).radius = markedRootPlumbingRadius)
    (href : boundaryAnchor (rootData (actualD hT1_12 hT3)) = referenceParameter)
    (E : CompactLift F actual_printed_configuration_covering 2) :
    let D := rootData (actualD hT1_12 hT3)
    let coord := markedReferencePrymRationalCoordinates ∘
      comparison D (marked_reference_prym_based_match D)
    let y := (comparison D (marked_reference_prym_based_match D)).symm
      (markedReferencePrymRationalCoordinates.symm (Pi.basisFun ParabolicK _ (Sum.inr 1)))
    let A := atAnchor D hr href E
    coord (transport (a := index D) (b := index D) A.val A.property y) =
      Matrix.toLin' (1 + (-(markedRootPlumbingCenterOrder : ParabolicK)) • g34b_N 2)
        (Pi.basisFun ParabolicK _ (Sum.inr 1)) := by
  exact compact_lift_generator_two_column_in_selected_frame_aux
    (rootData (actualD hT1_12 hT3)) hr href E

#print axioms actualD_powered_braid_generator_two_column_aux

end HodgeLean.Foundations.Program.G34Native.MarkedActualPoweredBraid
