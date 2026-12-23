module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBasePrymTransportPaperProofs
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseAmbientHolomorphic
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseAmbientPolarization
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseAmbientFlat
public import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreMonodromy
public import HodgeLean.Foundations.Program.G34Native.PrintedCommonWindowWalks

/-! Implication from the hypotheses of `full_base_printed_forward_of_columns`, required only at
the points of the paper's root polydisc of radius `r ≤ 1` (included without rescaling, positive
real parts), to the printed forward comparison at those points. Only the restriction is stated:
`hstable`, `hrank`, `hunit` and `hSquare` are quantified over `rootInclusion hr1 w`; `h`, `hF`, `hQ`,
`hcols`, `hs`, `hu`, `ε`, `c` stay the consumer's binders. The marking of the positive
eigensummand is a binder `marking`; `marking := positiveMark` gives the consumer's form. -/

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.Adapters HodgeLean.RealDefs
open scoped BigOperators Matrix UpperHalfPlane TensorProduct
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBasePrymTransportPaper

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)
open MarkedPrintedUnitSlit (chart select point pullback_mem)
open MarkedFullBasePrymTransport (periods filtration form integralAssembly integralData)
open MarkedFullSlitFrame (HasColumns pullback plane head projected embed mark)
open MarkedFullSlitMarking (chartPoint referenceComparison printedUntwist)
open MarkedPaperBase (rootPolydisc)
open MarkedPhiPaperScope (rootInclusion)

local notation "Block" => (Fin 4 → ℂ)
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

set_option maxHeartbeats 400000 in
/-- Restrict the printed forward comparison to the paper's root polydisc of radius `r ≤ 1`,
included in the unit punctured polydisc without rescaling: if the pointwise hypotheses of the
full-base consumer hold at the points `rootInclusion hr1 w` of positive real part, then at each such
point the untwisted retained plane is the printed smoothing plane, for any marking `marking` of
the positive eigensummand that makes the square `hSquare` commute.
Source: B. Severn, weil-qsqrt3 v1.5, §8.2 (nilpotent orbit form of the lifted period map,
TeX line 494) on the root polydisc of §8.1, Lemma 8.2 (TeX lines 475–482);
`MarkedFullBasePrymTransportApply.full_base_printed_forward_of_columns`. -/
theorem paper_root_printed_forward_of_columns
    (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hcols : HasColumns D)
    (hstable : ∀ (w : rootPolydisc 17 r) (hw : ∀ j, 0 < ((rootInclusion hr1 w).val j).re) x,
      x ∈ plane D (point (rootInclusion hr1 w) hw).val (hscale (point (rootInclusion hr1 w) hw)) →
        marked_diagonal_operator D x ∈
          plane D (point (rootInclusion hr1 w) hw).val (hscale (point (rootInclusion hr1 w) hw)))
    (hs : ∀ left, Function.Surjective (head (projected D hcols left 0)))
    (hrank : ∀ (w : rootPolydisc 17 r) (hw : ∀ j, 0 < ((rootInclusion hr1 w).val j).re) left,
      Module.finrank ℂ
        (LinearMap.range (projected D hcols left (point (rootInclusion hr1 w) hw).val).toLinearMap) ≤ 4)
    (hunit : ∀ (w : rootPolydisc 17 r) (hw : ∀ j, 0 < ((rootInclusion hr1 w).val j).re) left,
      IsUnit (head (boundary_reduceFrameAt 0 (projected D hcols left) (hs left)
        (point (rootInclusion hr1 w) hw).val)))
    (hu : ∀ j, IsNilpotent
      ((boundary_monodromy (D).variation (fun _ ↦ (D).reference) j).toLinearMap - 1))
    (ε : ℤ) (c : Fin 17 → ℕ)
    (marking : ∀ t : marked_smoothing_domain chart, (Block × Block) ≃ₗ[ℂ]
      Module.End.eigenspace (((PrintedPrym).fiber (select t)).W.J.baseChange ℂ) fibreRoot)
    (hSquare : ∀ (w : rootPolydisc 17 r) (hw : ∀ j, 0 < ((rootInclusion hr1 w).val j).re),
      referenceComparison D (rootInclusion hr1 w) hw ∘ₗ embed D true ∘ₗ
        printedUntwist ε c (chartPoint D (rootInclusion hr1 w) hw).val =
          (Module.End.eigenspace (((PrintedPrym).fiber
            (select (chartPoint D (rootInclusion hr1 w) hw))).W.J.baseChange ℂ) fibreRoot).subtype ∘ₗ
            (marking (chartPoint D (rootInclusion hr1 w) hw)).toLinearMap) :
    let frame := boundary_reduceFrameAt 0 (projected D hcols true) (hs true)
    let headMatrix := fun t ↦ LinearMap.toMatrix'
      (((ContinuousLinearMap.fst ℂ Block Block).comp (frame t)).toLinearMap)
    let tailMatrix := fun t ↦ LinearMap.toMatrix'
      (((ContinuousLinearMap.snd ℂ Block Block).comp (frame t)).toLinearMap)
    ∀ (w : rootPolydisc 17 r) (hw : ∀ j, 0 < ((rootInclusion hr1 w).val j).re),
      let t := point (rootInclusion hr1 w) hw
      (LinearMap.range ((Matrix.toLin' (headMatrix t)).prod (Matrix.toLin' (tailMatrix t)))).map
        ((LinearEquiv.sumArrowLequivProdArrow (Fin 4) (Fin 4) ℂ ℂ).toLinearMap ∘ₗ
          (LinearMap.id + Matrix.toLin'
            (∑ j, (Complex.log (t.val j) / (2 * Real.pi * Complex.I)) • g34b_Mlog hp_embed ε c j)) ∘ₗ
          (chartL).symm.toLinearMap) =
        marked_smoothing_plane (select t) fibreRoot (marking t) :=
  paper_root_printed_forward_of_columns_aux hcover hmono walks h hF hQ r hr0 hr1 hcols hstable hs hrank hunit hu ε c marking hSquare

set_option maxHeartbeats 400000 in
example
    (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hcols : HasColumns D)
    (hstable : ∀ (w : rootPolydisc 17 r) (hw : ∀ j, 0 < ((rootInclusion hr1 w).val j).re) x,
      x ∈ plane D (point (rootInclusion hr1 w) hw).val (hscale (point (rootInclusion hr1 w) hw)) →
        marked_diagonal_operator D x ∈
          plane D (point (rootInclusion hr1 w) hw).val (hscale (point (rootInclusion hr1 w) hw)))
    (hs : ∀ left, Function.Surjective (head (projected D hcols left 0)))
    (hrank : ∀ (w : rootPolydisc 17 r) (hw : ∀ j, 0 < ((rootInclusion hr1 w).val j).re) left,
      Module.finrank ℂ
        (LinearMap.range (projected D hcols left (point (rootInclusion hr1 w) hw).val).toLinearMap) ≤ 4)
    (hunit : ∀ (w : rootPolydisc 17 r) (hw : ∀ j, 0 < ((rootInclusion hr1 w).val j).re) left,
      IsUnit (head (boundary_reduceFrameAt 0 (projected D hcols left) (hs left)
        (point (rootInclusion hr1 w) hw).val)))
    (hu : ∀ j, IsNilpotent
      ((boundary_monodromy (D).variation (fun _ ↦ (D).reference) j).toLinearMap - 1))
    (ε : ℤ) (c : Fin 17 → ℕ)
    (marking : ∀ t : marked_smoothing_domain chart, (Block × Block) ≃ₗ[ℂ]
      Module.End.eigenspace (((PrintedPrym).fiber (select t)).W.J.baseChange ℂ) fibreRoot)
    (hSquare : ∀ (w : rootPolydisc 17 r) (hw : ∀ j, 0 < ((rootInclusion hr1 w).val j).re),
      referenceComparison D (rootInclusion hr1 w) hw ∘ₗ embed D true ∘ₗ
        printedUntwist ε c (chartPoint D (rootInclusion hr1 w) hw).val =
          (Module.End.eigenspace (((PrintedPrym).fiber
            (select (chartPoint D (rootInclusion hr1 w) hw))).W.J.baseChange ℂ) fibreRoot).subtype ∘ₗ
            (marking (chartPoint D (rootInclusion hr1 w) hw)).toLinearMap)
    (w : rootPolydisc 17 r) (hw : ∀ j, 0 < ((rootInclusion hr1 w).val j).re) :
    let frame := boundary_reduceFrameAt 0 (projected D hcols true) (hs true)
    let headMatrix := fun t ↦ LinearMap.toMatrix'
      (((ContinuousLinearMap.fst ℂ Block Block).comp (frame t)).toLinearMap)
    let tailMatrix := fun t ↦ LinearMap.toMatrix'
      (((ContinuousLinearMap.snd ℂ Block Block).comp (frame t)).toLinearMap)
    let t := point (rootInclusion hr1 w) hw
    (LinearMap.range ((Matrix.toLin' (headMatrix t)).prod (Matrix.toLin' (tailMatrix t)))).map
      ((LinearEquiv.sumArrowLequivProdArrow (Fin 4) (Fin 4) ℂ ℂ).toLinearMap ∘ₗ
        (LinearMap.id + Matrix.toLin'
          (∑ j, (Complex.log (t.val j) / (2 * Real.pi * Complex.I)) • g34b_Mlog hp_embed ε c j)) ∘ₗ
        (chartL).symm.toLinearMap) =
      marked_smoothing_plane (select t) fibreRoot (marking t) :=
  paper_root_printed_forward_of_columns hcover hmono walks h hF hQ r hr0 hr1 hcols hstable hs hrank hunit hu ε c marking hSquare w hw

end

open MarkedFullBaseAmbientHolomorphic (HasLocalPeriodKernelMatrices)
open MarkedFullBaseAmbientFlat (HasMatchedCrossings)

local notation "actualCover" => MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
local notation "actualMonodromy" => MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "actualWalks" => printedCommonWindow_hasWalks actualCover actualMonodromy

set_option maxHeartbeats 400000 in
/-- The polarized family on the actual full base, along main's route
`polarizedFamily_of_ambient ← full_base_ambient_polarization_of_holomorphic_and_flat ←
(full_base_ambient_holomorphic_of_local_frames ∘ full_base_period_kernel_local_frames) + flat_of_matchedCrossings`,
from the two hypotheses `hmat` and `hgeom`.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3), v1.5 §3.2 Lemma 3.3 and §8.1 Lemma 8.2 (checked against source), for the polarized Prym factor and local base change.
The exact transport is supplied by the Lean declarations named above. -/
theorem actualRoutePolarized
    (hmat : HasLocalPeriodKernelMatrices actualCover actualMonodromy actualWalks)
    (hgeom : HasMatchedCrossings actualCover actualMonodromy actualWalks) :
    b2_IsPolarizedTorusFamily (Fin 17 → ℂ) (B := boundary_punctured 17)
      (MarkedFullBasePrymTransport.periods actualCover actualMonodromy actualWalks)
      (MarkedFullBasePrymTransport.filtration actualCover actualMonodromy actualWalks)
      (MarkedFullBasePrymTransport.form actualCover actualMonodromy actualWalks) :=
  MarkedFullBasePrymTransport.polarizedFamily_of_ambient actualCover actualMonodromy actualWalks
    (MarkedFullBaseAmbientPolarization.full_base_ambient_polarization_of_holomorphic_and_flat
      actualCover actualMonodromy actualWalks
      (MarkedFullBaseAmbientHolomorphic.full_base_ambient_holomorphic_of_local_frames
        actualCover actualMonodromy actualWalks
        (MarkedFullBaseAmbientHolomorphic.full_base_period_kernel_local_frames
          actualCover actualMonodromy actualWalks hmat))
      (MarkedFullBaseAmbientFlat.flat_of_matchedCrossings actualCover actualMonodromy actualWalks
        hgeom))

end HodgeLean.Foundations.Program.G34Native.MarkedFullBasePrymTransportPaper
