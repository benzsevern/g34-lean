module
public import HodgeLean.Foundations.Program.G34Native.MarkedActualEigenMarkDefs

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
public theorem actualEigenMark_square_aux (i : V ≃ₗ[ℂ] E) :
    ((F).app (o ref)).hom ∘ₗ (actualEigenMark hT1_12 hT2 hT3 i).toLinearMap =
      (E).subtype ∘ₗ i.toLinearMap := by
  apply LinearMap.ext
  intro x
  change ((LinearEquiv.ofEq _ _
    (congrArg (fun J ↦ Module.End.eigenspace J lambda)
      (actualAction_ref hT1_12 hT2 hT3).symm) (i x)).val) = (i x).val
  exact LinearEquiv.coe_ofEq_apply _ _

#print axioms actualEigenMark_square_aux

end HodgeLean.Foundations.Program.G34Native.MarkedActualEigenTransport
