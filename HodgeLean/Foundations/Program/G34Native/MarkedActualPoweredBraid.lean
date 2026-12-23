module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedActualPoweredBraidProofs

/-! The selected Appendix A frame gives the generator-2 column on the sixth
basis vector for abstract root data with the reference radius and anchor.
The actual diagonal assembly specializes this comparison for one column of the
`MarkedPhiPoweredTransportSplit.route_rational_action` braid premise. -/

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

set_option maxHeartbeats 400000 in
/-- The inverse based lift at generator 2 sends the sixth basis vector to its signed column
in the rational coordinates of the chosen explicit Appendix A cell family.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for Q(√−3), v1.5, §8.1, Lemmas 8.1 and 8.2, and Appendix A (checked against source). -/
theorem actualD_powered_braid_generator_two_column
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
        (Pi.basisFun ParabolicK _ (Sum.inr 1)) :=
  actualD_powered_braid_generator_two_column_aux hT1_12 hT3 hr href E

#print axioms actualD_powered_braid_generator_two_column

set_option maxHeartbeats 400000 in
/-- The chosen Appendix A frame reads the generator-2 compact lift on the sixth basis vector
for abstract root data with the reference anchor and radius.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for Q(√−3), v1.5, §8.1, Lemmas 8.1 and 8.2, and Appendix A (checked against source). -/
theorem compact_lift_generator_two_column_in_selected_frame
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
        (Pi.basisFun ParabolicK _ (Sum.inr 1)) :=
  compact_lift_generator_two_column_in_selected_frame_aux D hr href E

#print axioms compact_lift_generator_two_column_in_selected_frame

end HodgeLean.Foundations.Program.G34Native.MarkedActualPoweredBraid
