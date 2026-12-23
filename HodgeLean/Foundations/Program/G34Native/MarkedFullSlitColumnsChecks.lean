module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullSlitColumns
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBasePrymTransportApply
import HodgeLean.Foundations.Program.PeriodBoundary.BoundarySimultaneousLog
import HodgeLean.Foundations.Program.WeilPeriod.WeilMemberHodgeDimensions
import HodgeLean.Foundations.Program.LimitMixedHodgeBorBorel

/-! Consumer and evidence checks for `MarkedFullSlitColumns.hasColumns_of_graph_chart`
and `boundary_graph_columns` at `MarkedFullSlitFrame.HasColumns`. -/

public section

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.Adapters HodgeLean.RealDefs
open scoped BigOperators Matrix UpperHalfPlane TensorProduct
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullSlitColumns

section General

variable {W : TopologicalSpace.Opens (Fin 17 → ℂ)} {s : marked_smoothing_domain W → PrintedCoverIndex}

-- `boundary_graph_columns` applied to the untwisted plane of `D` gives every field of `HasColumns D`.
set_option maxHeartbeats 400000 in
example (D : MarkedDiagonalIntegralData W s)
    (π : (D.variation.L.cFiber (boundary_cover 17 fun _ ↦ D.reference)) →ₗ[ℂ] ((Fin (Module.finrank ℂ (D.variation.F 1 (boundary_cover 17 fun _ ↦ D.reference)))) → ℂ))
    (U U₀ : TopologicalSpace.Opens (Fin 17 → ℂ)) (h0 : (0 : Fin 17 → ℂ) ∈ U)
    (hcover : ∀ t : marked_smoothing_domain W, MarkedFullSlitFrame.pullback D t.val ∈ U)
    (hboundary : ∀ u ∈ U, u ∉ boundary_punctured 17 → u ∈ U₀)
    (τ₀ : (Fin (Module.finrank ℂ (D.variation.F 1 (boundary_cover 17 fun _ ↦ D.reference)))) → (Fin 17 → ℂ) → (D.variation.L.cFiber (boundary_cover 17 fun _ ↦ D.reference)))
    (hτ₀ : ∀ i, AnalyticOnNhd ℂ (fun u ↦ d1_coord _ (τ₀ i u)) U₀)
    (hτ₀π : ∀ u ∈ U₀, LinearIndependent ℂ (fun i ↦ π (τ₀ i u)))
    (hτ₀span : ∀ z, (boundary_cover 17 z).val ∈ U₀ →
      Submodule.span ℂ (Set.range fun i ↦ τ₀ i (boundary_cover 17 z).val) =
        boundary_untwisted D.variation (fun _ ↦ D.reference) z 1)
    (hloc : ∀ a ∈ U, a ∈ boundary_punctured 17 →
      ∃ Ua : TopologicalSpace.Opens (Fin 17 → ℂ), a ∈ Ua ∧
        ∃ τ : (Fin (Module.finrank ℂ (D.variation.F 1 (boundary_cover 17 fun _ ↦ D.reference)))) → (Fin 17 → ℂ) → (D.variation.L.cFiber (boundary_cover 17 fun _ ↦ D.reference)),
          (∀ i, AnalyticOnNhd ℂ (fun u ↦ d1_coord _ (τ i u)) Ua) ∧
          (∀ u ∈ Ua, LinearIndependent ℂ (fun i ↦ τ i u)) ∧
          (∀ z, (boundary_cover 17 z).val ∈ Ua →
            Submodule.span ℂ (Set.range fun i ↦ τ i (boundary_cover 17 z).val) =
              boundary_untwisted D.variation (fun _ ↦ D.reference) z 1))
    (htrans : ∀ z, (boundary_cover 17 z).val ∈ U →
      Disjoint (boundary_untwisted D.variation (fun _ ↦ D.reference) z 1) (LinearMap.ker π)) :
    MarkedFullSlitFrame.HasColumns D := by
  obtain ⟨σ, hσ, hind, hspan, -⟩ := boundary_graph_columns
    (fun z ↦ boundary_untwisted D.variation (fun _ ↦ D.reference) z 1) π U U₀ hboundary
    τ₀ hτ₀ hτ₀π hτ₀span hloc htrans
  exact ⟨U, h0, hcover, σ, hσ, hind, hspan⟩

/-- The common Hodge rank of `D` at its reference point is eight.
Source: `MarkedDiagonalIntegralDataOf.compare_filtration`, `weil_member_hodge_dimensions`
and `g34h_fiber_polarized`. -/
theorem reference_hodge_finrank (D : MarkedDiagonalIntegralData W s) :
    Module.finrank ℂ (D.variation.F 1 (boundary_cover 17 fun _ ↦ D.reference)) = 8 := by
  let b := boundary_cover 17 fun _ ↦ D.reference
  let hb := D.reference_pos
  let t : marked_smoothing_domain W := ⟨_, D.chart_mem b hb⟩
  let family := markedPrintedGeometricPrymFamily.toPrymFamily
  let P := family.fiber (s t)
  let c := LinearEquiv.baseChange ℚ ℂ _ _ (D.compare b hb)
  have hFc : (D.variation.F 1 b).map c.toLinearMap = b60c_F P := D.compare_filtration b hb
  let := (torusCohomology_cupProductOf P.X).finite
  have hd := (weil_member_hodge_dimensions P (g34h_fiber_polarized family (s t))).1
  calc Module.finrank ℂ (D.variation.F 1 b)
      = Module.finrank ℂ ((D.variation.F 1 b).map c.toLinearMap) := (c.finrank_map_eq _).symm
    _ = Module.finrank ℂ (b60c_F P) := by rw [hFc]
    _ = 8 := hd.trans (by norm_num)

example (D : MarkedDiagonalIntegralData W s) :
    0 < Module.finrank ℂ (D.variation.F 1 (boundary_cover 17 fun _ ↦ D.reference)) := by
  rw [reference_hodge_finrank D]
  norm_num

-- Non-vacuity: at the explicit positive-slit point `boundary_cover 17 zRef` the zero column
-- family spans `⊥`, while the untwisted plane has rank eight, so the spanning equality of
-- `HasColumns` fails for the zero family there.
set_option maxHeartbeats 400000 in
example (D : MarkedDiagonalIntegralData W s)
    (hu : ∀ j, IsNilpotent
      ((boundary_monodromy D.variation (fun _ ↦ D.reference) j).toLinearMap - 1)) :
    (∀ j, 0 < ((boundary_cover 17 fun _ ↦ D.reference).val j).re) ∧
      Submodule.span ℂ (Set.range fun _ : (Fin (Module.finrank ℂ (D.variation.F 1 (boundary_cover 17 fun _ ↦ D.reference)))) ↦ (0 : (D.variation.L.cFiber (boundary_cover 17 fun _ ↦ D.reference)))) = ⊥ ∧
      Module.finrank ℂ
        (boundary_untwisted D.variation (fun _ ↦ D.reference) (fun _ ↦ D.reference) 1) = 8 ∧
      Submodule.span ℂ (Set.range fun _ : (Fin (Module.finrank ℂ (D.variation.F 1 (boundary_cover 17 fun _ ↦ D.reference)))) ↦ (0 : (D.variation.L.cFiber (boundary_cover 17 fun _ ↦ D.reference)))) ≠
        boundary_untwisted D.variation (fun _ ↦ D.reference) (fun _ ↦ D.reference) 1 := by
  have hrank : Module.finrank ℂ
      (boundary_untwisted D.variation (fun _ ↦ D.reference) (fun _ ↦ D.reference) 1) = 8 :=
    (boundary_untwisted_finrank D.variation _ hu _ 1).trans (reference_hodge_finrank D)
  have hzero : Submodule.span ℂ (Set.range fun _ : (Fin (Module.finrank ℂ (D.variation.F 1 (boundary_cover 17 fun _ ↦ D.reference)))) ↦ (0 : (D.variation.L.cFiber (boundary_cover 17 fun _ ↦ D.reference)))) = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro x ⟨i, rfl⟩
    rfl
  refine ⟨D.reference_pos, hzero, hrank, fun h ↦ ?_⟩
  rw [← h, hzero, finrank_bot] at hrank
  exact absurd hrank (by norm_num)

-- Non-vacuity tied to `U`: every `U` of `HasColumns D` contains `0`, and at
-- `0` the zero column family is not linearly independent, since the Hodge rank is eight.
example (D : MarkedDiagonalIntegralData W s) (U : TopologicalSpace.Opens (Fin 17 → ℂ))
    (h0 : (0 : Fin 17 → ℂ) ∈ U) :
    ¬ ∀ u ∈ U, LinearIndependent ℂ
      (fun _ : Fin (Module.finrank ℂ (D.variation.F 1 (boundary_cover 17 fun _ ↦ D.reference))) ↦
        (0 : D.variation.L.cFiber (boundary_cover 17 fun _ ↦ D.reference))) := by
  intro h
  have hpos : 0 < Module.finrank ℂ (D.variation.F 1 (boundary_cover 17 fun _ ↦ D.reference)) := by
    rw [reference_hodge_finrank D]
    norm_num
  exact (h 0 h0).ne_zero ⟨0, hpos⟩ rfl

-- Inhabitability of the chart rank in `hgraph`: the reference fibre has twice
-- the Hodge rank, so a chart `π` onto `Cols → ℂ` whose kernel is transverse to the untwisted
-- plane has a kernel of rank `finrank Ref - 8 = 8`, the rank of `I_C`.
open HodgeBlocks in
set_option maxHeartbeats 400000 in
/-- The reference fibre of `D` has twice its Hodge rank (weight one, polarized).
Source: Griffiths–Harris, *Principles of Algebraic Geometry*, Ch. 2, §6 (Riemann bilinear
relations); `e1bor_IsSiegelPoint.two_mul_finrank`. -/
theorem reference_fiber_finrank (D : MarkedDiagonalIntegralData W s) :
    Module.finrank ℂ (D.variation.L.cFiber (boundary_cover 17 fun _ ↦ D.reference)) =
      2 * Module.finrank ℂ (D.variation.F 1 (boundary_cover 17 fun _ ↦ D.reference)) := by
  let b := boundary_cover 17 fun _ ↦ D.reference
  have hpol : d1_IsPolarizedFiltration 1 (D.variation.Q b) (fun p ↦ D.variation.F p b) :=
    D.weight_one ▸ D.variation.polarized b
  have hS : e1bor_IsSiegelPoint (D.variation.Q b) (D.variation.F 1 b) :=
    { isCompl := by simpa using hpol.hodge.isCompl 1
      isotropic := fun x hx y hy ↦ hpol.riemann_first 1 x hx y (by simpa using hy)
      pos := fun x hx h0' ↦ by
        have h := hpol.riemann_second 1 0 (by norm_num) x
          (by
            rw [d1hs_hodgePiece_of_eq (by norm_num)]
            refine ⟨hx, ?_⟩
            simp only [D.effective b]
            exact ⟨sigmaQ _ x, Submodule.mem_top, sigmaQ_involutive _ x⟩) h0'
        simpa [Iexp, e1bor_hq] using h }
  exact hS.two_mul_finrank.symm

example (D : MarkedDiagonalIntegralData W s) :
    Module.finrank ℂ (D.variation.L.cFiber (boundary_cover 17 fun _ ↦ D.reference)) - 8 = 8 := by
  have h1 := reference_fiber_finrank D
  have h2 := reference_hodge_finrank D
  omega

end General

namespace ConsumerCheck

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

-- The consumer `full_base_printed_forward_of_columns` with `hcols` supplied
-- (`hasColumns_of_graph_chart D hu (hscale) hgraph`);
-- the remaining binders are copied from its header.
set_option warningAsError true in
set_option pp.sorrySource true in
set_option maxHeartbeats 400000 in
example
    (hu : ∀ j, IsNilpotent
      ((boundary_monodromy (D).variation (fun _ ↦ (D).reference) j).toLinearMap - 1))
    (hgraph : ∃ π : (D).variation.L.cFiber (boundary_cover 17 fun _ ↦ (D).reference) →ₗ[ℂ]
        (Fin (Module.finrank ℂ ((D).variation.F 1 (boundary_cover 17 fun _ ↦ (D).reference))) → ℂ),
      (∀ z, Disjoint (boundary_untwisted (D).variation (fun _ ↦ (D).reference) z 1)
        (LinearMap.ker π)) ∧
      ∃ U₀ : TopologicalSpace.Opens (Fin 17 → ℂ), (0 : Fin 17 → ℂ) ∈ U₀ ∧
        ∃ τ : Fin (Module.finrank ℂ ((D).variation.F 1 (boundary_cover 17 fun _ ↦ (D).reference))) →
            (Fin 17 → ℂ) → (D).variation.L.cFiber (boundary_cover 17 fun _ ↦ (D).reference),
          (∀ i, AnalyticOnNhd ℂ (fun u ↦ d1_coord _ (τ i u)) U₀) ∧
          (∀ z, (boundary_cover 17 z).val ∈ U₀ →
            Submodule.span ℂ (Set.range fun i ↦ τ i (boundary_cover 17 z).val) =
              boundary_untwisted (D).variation (fun _ ↦ (D).reference) z 1) ∧
          LinearIndependent ℂ (fun i ↦ π (τ i 0)))
    (hstable : ∀ (t : marked_smoothing_domain chart) x, x ∈ plane D t.val (hscale t) →
      marked_diagonal_operator D x ∈ plane D t.val (hscale t))
    (hs : ∀ left, Function.Surjective
      (head (projected D (hasColumns_of_graph_chart D hu (hscale) hgraph) left 0)))
    (hrank : ∀ (t : marked_smoothing_domain chart) left,
      Module.finrank ℂ (LinearMap.range
        (projected D (hasColumns_of_graph_chart D hu (hscale) hgraph) left t.val).toLinearMap) ≤ 4)
    (hunit : ∀ (t : marked_smoothing_domain chart) left,
      IsUnit (head (boundary_reduceFrameAt 0
        (projected D (hasColumns_of_graph_chart D hu (hscale) hgraph) left) (hs left) t.val)))
    (ε : ℤ) (c : Fin 17 → ℕ)
    (hSquare : ∀ (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re),
      referenceComparison D b hb ∘ₗ embed D true ∘ₗ
        printedUntwist ε c (chartPoint D b hb).val =
          printedInclusion (s := select) (chartPoint D b hb)) :
    let frame := boundary_reduceFrameAt 0
      (projected D (hasColumns_of_graph_chart D hu (hscale) hgraph) true) (hs true)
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
  MarkedFullBasePrymTransportApply.full_base_printed_forward_of_columns
    hcover hmono walks h hF hQ (hasColumns_of_graph_chart D hu (hscale) hgraph)
    hstable hs hrank hunit hu ε c hSquare

end ConsumerCheck

end HodgeLean.Foundations.Program.G34Native.MarkedFullSlitColumns
