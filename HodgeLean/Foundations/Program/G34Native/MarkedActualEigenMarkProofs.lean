module
public import HodgeLean.Foundations.Program.G34Native.MarkedActualEigenTransport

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
public theorem actualAction_ref_aux :
    actualComplexAction hT1_12 hT2 hT3 ref = marked_diagonal_operator D := by
  let e := (D).compare ref (D).reference_pos
  let J := ((Prym).fiber (select ⟨_, (D).chart_mem ref (D).reference_pos⟩)).W.J
  let A := (actualRationalAction_exists hT1_12 hT2 hT3).choose ref
  have hconj : A = e.symm.toLinearMap ∘ₗ (J ∘ₗ e.toLinearMap) := by
    apply LinearMap.ext
    intro x
    change A x = e.symm (J (e x))
    apply e.injective
    rw [e.apply_symm_apply]
    exact (actualRationalAction_exists hT1_12 hT2 hT3).choose_spec.2
      ref (D).reference_pos x
  change A.baseChange ℂ =
    e.symm.toLinearMap.baseChange ℂ ∘ₗ (J.baseChange ℂ ∘ₗ e.toLinearMap.baseChange ℂ)
  rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, hconj]

#print axioms actualAction_ref_aux

end HodgeLean.Foundations.Program.G34Native.MarkedActualEigenTransport
