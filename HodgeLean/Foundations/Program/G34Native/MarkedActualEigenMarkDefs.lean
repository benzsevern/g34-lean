module
public import HodgeLean.Foundations.Program.G34Native.MarkedActualEigenMarkProofs

noncomputable section

open CategoryTheory
open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open scoped TensorProduct UpperHalfPlane

namespace HodgeLean.Foundations.Program.G34Native.MarkedActualEigenTransport

open MarkedFullBasePrymTransport (periods filtration form integralAssembly integralData)
open MarkedPrintedUnitSlit (point select)

local notation "B" => boundary_punctured 17
local notation "o" => FundamentalGroupoid.mk
local notation "hcover" => MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
local notation "hmono" => MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "walks" => printedCommonWindow_hasWalks hcover hmono
local notation "H" => periods hcover hmono walks
local notation "Fil" => filtration hcover hmono walks
local notation "Q" => form hcover hmono walks
local notation "Prym" => markedPrintedGeometricPrymFamily.toPrymFamily

variable
    (hT1_12 : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) H Fil Q)

set_option hygiene false in
local notation "VHS" => b2b_vhs (Fin 17 → ℂ) H Fil Q hT1_12

variable
    (hT2 : ∀ (b : B) (hb : ∀ j, 0 < (b.val j).re),
      ((VHS).F 1 b).map (((integralAssembly hcover hmono walks hT1_12).choose b hb).toLinearMap.baseChange ℂ) =
        b60c_F ((Prym).fiber (select (point b hb))))
    (hT3 : ∀ (b : B) (hb : ∀ j, 0 < (b.val j).re) x y,
      let k := select (point b hb)
      let compare := (integralAssembly hcover hmono walks hT1_12).choose b hb
      (VHS).Q b x y =
        polarizationForm (torusCohomology_cupProductOf ((Prym).fiber k).X)
          ((Prym).nondegenerate k) (compare x) (compare y))

local notation "data" => integralData hcover hmono walks hT1_12 hT2 hT3
local notation "D" => Subtype.val data
local notation "T" => MarkedPhiSlitTransportChecksProofs.complexTransportFunctor
  (d1_PolarizedVHS.L (MarkedDiagonalIntegralDataOf.variation D))
local notation "lambda" => (2 * hp_embed g34b_ω + 1)
local notation "ref" => boundary_cover 17 (fun _ ↦ MarkedDiagonalIntegralDataOf.reference D)

local notation "V" => ((Fin 4 ⊕ Fin 4) → ℂ)
local notation "E" => Module.End.eigenspace (marked_diagonal_operator D) lambda
local notation "M" => actualEigenTransport hT1_12 hT2 hT3
local notation "F" => actualEigenInclusion hT1_12 hT2 hT3

set_option maxHeartbeats 400000 in
/-- Identify the actual complex action with the marked Prym operator at the positive reference.
Source: G34 v1.5, §3.2, proof of Lemma 3.5, using the positive-slit period comparison. -/
public theorem actualAction_ref :
    actualComplexAction hT1_12 hT2 hT3 ref = marked_diagonal_operator D :=
  actualAction_ref_aux hT1_12 hT2 hT3

#print axioms actualAction_ref

set_option maxHeartbeats 400000 in
/-- Move the reference mark to the actual eigenspace by identifying the two operators
in the same ambient coordinates.
Source: G34 v1.5, §8.2, proof of Lemma 8.3, using the selected embedding. -/
@[expose] public def actualEigenMark (i : V ≃ₗ[ℂ] E) : V ≃ₗ[ℂ] (M).obj (o ref) :=
  i.trans (LinearEquiv.ofEq _ _
    (congrArg (fun J ↦ Module.End.eigenspace J lambda) (actualAction_ref hT1_12 hT2 hT3).symm))

#print axioms actualEigenMark

end HodgeLean.Foundations.Program.G34Native.MarkedActualEigenTransport
