module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBasePrymTransportApplyProofs

/-! Implication from the full-base integral Prym assembly, the common analytic frame,
and the marking square to the A6 forward comparison on the printed unit slit. -/

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.Adapters HodgeLean.RealDefs
open scoped BigOperators Matrix UpperHalfPlane TensorProduct
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBasePrymTransportApply

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)
open MarkedPrintedUnitSlit (chart select point pullback_mem)
open MarkedPrintedBaseComparison (fullBaseIndex fullBasePeriods)
open MarkedFullBasePrymTransport (periods filtration form integralAssembly integralData)
open MarkedFullSlitFrame (HasColumns pullback plane head projected embed mark split_of_common_columns)
open MarkedFullSlitMarking (chartPoint referenceComparison printedUntwist printedInclusion
  printedPlane positiveMark full_slit_marking_of_square)

local notation "Block" => (Fin 4 → ℂ)
local notation "root" => (hp_embed QuadraticAlgebra.omega)
local notation "fibreRoot" => (2 * hp_embed g34b_ω + 1)
local notation "chartL" => marked_root_limit_chart true

section

variable
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))

local notation "PrintedPrym" => markedPrintedGeometricPrymFamily.toPrymFamily

variable
    (h : b2_IsPolarizedTorusFamily (Fin 17 → ℂ) (B := boundary_punctured 17)
      (MarkedFullBasePrymTransport.periods hcover hmono walks)
      (MarkedFullBasePrymTransport.filtration hcover hmono walks)
      (MarkedFullBasePrymTransport.form hcover hmono walks))
    (hF : ∀ (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re),
      ((b2b_vhs (Fin 17 → ℂ) (B := boundary_punctured 17)
      (MarkedFullBasePrymTransport.periods hcover hmono walks)
      (MarkedFullBasePrymTransport.filtration hcover hmono walks)
      (MarkedFullBasePrymTransport.form hcover hmono walks) h).F 1 b).map
        (((integralAssembly hcover hmono walks h).choose b hb).toLinearMap.baseChange ℂ) =
      b60c_F ((PrintedPrym).fiber (select (point b hb))))
    (hQ : ∀ (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) x y,
      let k := select (point b hb)
      let compare := (integralAssembly hcover hmono walks h).choose b hb
      (b2b_vhs (Fin 17 → ℂ) (B := boundary_punctured 17)
      (MarkedFullBasePrymTransport.periods hcover hmono walks)
      (MarkedFullBasePrymTransport.filtration hcover hmono walks)
      (MarkedFullBasePrymTransport.form hcover hmono walks) h).Q b x y =
        polarizationForm (torusCohomology_cupProductOf ((PrintedPrym).fiber k).X) ((PrintedPrym).nondegenerate k)
          (compare x) (compare y))

local notation "data" => integralData hcover hmono walks h hF hQ
local notation "D" => Subtype.val (data)
local notation "hscale" => pullback_mem (W := chart) (s := select) D
  (Subtype.property (data)) (inf_le_right : chart ≤ boundary_punctured 17)

set_option warningAsError true in
set_option pp.sorrySource true in
set_option maxHeartbeats 400000 in
/-- The retained left block gives the printed smoothing plane on the actual unit slit.
Source: `MarkedFullBasePrymTransport.integralData`, `split_of_common_columns`,
`full_slit_marking_of_square`, and `marked_smoothing_forward_of_inverse_range`. -/
theorem full_base_printed_forward_of_columns
    (hcols : HasColumns D)
    (hstable : ∀ (t : marked_smoothing_domain chart) x, x ∈ plane D t.val (hscale t) →
      marked_diagonal_operator D x ∈ plane D t.val (hscale t))
    (hs : ∀ left, Function.Surjective (head (projected D hcols left 0)))
    (hrank : ∀ (t : marked_smoothing_domain chart) left,
      Module.finrank ℂ (LinearMap.range (projected D hcols left t.val).toLinearMap) ≤ 4)
    (hunit : ∀ (t : marked_smoothing_domain chart) left,
      IsUnit (head (boundary_reduceFrameAt 0 (projected D hcols left) (hs left) t.val)))
    (hu : ∀ j, IsNilpotent
      ((boundary_monodromy (D).variation (fun _ ↦ (D).reference) j).toLinearMap - 1))
    (ε : ℤ) (c : Fin 17 → ℕ)
    (hSquare : ∀ (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re),
      referenceComparison D b hb ∘ₗ embed D true ∘ₗ
        printedUntwist ε c (chartPoint D b hb).val =
          printedInclusion (s := select) (chartPoint D b hb)) :
    let frame := boundary_reduceFrameAt 0 (projected D hcols true) (hs true)
    let headMatrix := fun t ↦ LinearMap.toMatrix'
      (((ContinuousLinearMap.fst ℂ Block Block).comp (frame t)).toLinearMap)
    let tailMatrix := fun t ↦ LinearMap.toMatrix'
      (((ContinuousLinearMap.snd ℂ Block Block).comp (frame t)).toLinearMap)
    ∀ t : marked_smoothing_domain chart,
      (LinearMap.range ((Matrix.toLin' (headMatrix t)).prod (Matrix.toLin' (tailMatrix t)))).map
        ((LinearEquiv.sumArrowLequivProdArrow (Fin 4) (Fin 4) ℂ ℂ).toLinearMap ∘ₗ
          (LinearMap.id + Matrix.toLin'
            (∑ j, (Complex.log (t.val j) / (2 * Real.pi * Complex.I)) • g34b_Mlog hp_embed ε c j)) ∘ₗ
          (chartL).symm.toLinearMap) =
        marked_smoothing_plane (select t) fibreRoot (positiveMark (W := chart) (s := select) t) :=
  full_base_printed_forward_of_columns_aux hcover hmono walks h hF hQ hcols hstable hs hrank hunit hu ε c hSquare

set_option maxHeartbeats 400000 in
example
    (hcols : HasColumns D)
    (hstable : ∀ (t : marked_smoothing_domain chart) x, x ∈ plane D t.val (hscale t) →
      marked_diagonal_operator D x ∈ plane D t.val (hscale t))
    (hs : ∀ left, Function.Surjective (head (projected D hcols left 0)))
    (hrank : ∀ (t : marked_smoothing_domain chart) left,
      Module.finrank ℂ (LinearMap.range (projected D hcols left t.val).toLinearMap) ≤ 4)
    (hunit : ∀ (t : marked_smoothing_domain chart) left,
      IsUnit (head (boundary_reduceFrameAt 0 (projected D hcols left) (hs left) t.val)))
    (hu : ∀ j, IsNilpotent
      ((boundary_monodromy (D).variation (fun _ ↦ (D).reference) j).toLinearMap - 1))
    (ε : ℤ) (c : Fin 17 → ℕ)
    (hSquare : ∀ (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re),
      referenceComparison D b hb ∘ₗ embed D true ∘ₗ
        printedUntwist ε c (chartPoint D b hb).val =
          printedInclusion (s := select) (chartPoint D b hb)) :
    let frame := boundary_reduceFrameAt 0 (projected D hcols true) (hs true)
    let headMatrix := fun t ↦ LinearMap.toMatrix'
      (((ContinuousLinearMap.fst ℂ Block Block).comp (frame t)).toLinearMap)
    let tailMatrix := fun t ↦ LinearMap.toMatrix'
      (((ContinuousLinearMap.snd ℂ Block Block).comp (frame t)).toLinearMap)
    ∀ t : marked_smoothing_domain chart,
      (LinearMap.range ((Matrix.toLin' (headMatrix t)).prod (Matrix.toLin' (tailMatrix t)))).map
        ((LinearEquiv.sumArrowLequivProdArrow (Fin 4) (Fin 4) ℂ ℂ).toLinearMap ∘ₗ
          (LinearMap.id + Matrix.toLin'
            (∑ j, (Complex.log (t.val j) / (2 * Real.pi * Complex.I)) • g34b_Mlog hp_embed ε c j)) ∘ₗ
          (chartL).symm.toLinearMap) =
        marked_smoothing_plane (select t) fibreRoot (positiveMark (W := chart) (s := select) t) :=
  full_base_printed_forward_of_columns hcover hmono walks h hF hQ hcols hstable hs hrank hunit hu ε c hSquare

#print axioms full_base_printed_forward_of_columns

end

end HodgeLean.Foundations.Program.G34Native.MarkedFullBasePrymTransportApply
