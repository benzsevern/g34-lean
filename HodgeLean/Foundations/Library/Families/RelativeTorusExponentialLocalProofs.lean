module

public import HodgeLean.Foundations.Library.Families.RelativeTorusExponentialDefs
import HodgeLean.Foundations.Library.Families.RelativeDimensionLocus
import HodgeLean.Foundations.Library.Families.SmoothPullbackEtaleFactorization
import HodgeLean.Foundations.Library.Families.SmoothPullbackAmbientSheet
import HodgeLean.Foundations.Library.Families.RelativeFibreExpTimeOne
import HodgeLean.Foundations.Library.Families.RelativeFibreExpPullbackChart

/-! # The exponential chart at the zero section over a continuous base
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Set Filter Metric Topology TopologicalSpace
open CategoryTheory.CartesianMonoidalCategory (toUnit)
open HodgeLean.Foundations.Program
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.Library.Families.RelativeTorusExponentialLocal

open RelativeTorusExponential (PullbackPoints fibreExp pointInPullback)
open RelativeDegreeOnePeriodCoordinates (fibreDimension)
open RelativeDimensionLocus (relTorus_exists_open_relDim)
open SmoothPullbackAtlas
open RelativeFibreExpTimeOne
open RelativeFibreExpPullbackChart (exists_pullback_chart_of_analytic_vertical_map)

theorem exists_local_fibreExp_zeroChart_aux
    {B : Type} [TopologicalSpace B] (M : Over (Spec ↧ℂ))
    (A : RelativeAbelianScheme M.left) (q : B → ComplexPoint M) (hq : Continuous q)
    (hP : ∀ b, IsProjective (b1_complexFiber A (q b)).total.hom) (b₀ : B) :
    ∃ (U : Opens B) (_ : b₀ ∈ U) (r : ℕ)
      (frame : ∀ b : U, (Fin r → ℂ) ≃ₗ[ℂ] (Fin (fibreDimension A (q b)) → ℂ))
      (e : OpenPartialHomeomorph (U × (Fin r → ℂ)) (PullbackPoints M A (fun b : U ↦ q b))),
      (∀ b : U, (b, 0) ∈ e.source) ∧
      Set.EqOn (fun p : U × (Fin r → ℂ) ↦
        pointInPullback A (fun b : U ↦ q b) p.1
          (fibreExp A (q p.1) (hP p.1) (frame p.1 p.2))) e e.source := by
  letI : GrpObj A.total := A.group
  let p := relTorus_totalProj M A
  have hη : η[A.total].left ≫ A.total.hom = 𝟙 M.left := Over.w η[A.total]
  let ηC : M ⟶ Over.mk (A.total.hom ≫ M.hom) :=
    Over.homMk η[A.total].left (by
      change η[A.total].left ≫ A.total.hom ≫ M.hom = M.hom
      rw [← Category.assoc, hη]
      exact Category.id_comp M.hom)
  let s (b : B) := Point.map ηC (q b)
  have hs : Continuous s := (Point.continuous_map ηC).comp hq
  have hsp (b : B) : Point.map p (s b) = q b := by
    apply Over.OverMorphism.ext
    change ((q b).left ≫ η[A.total].left) ≫ A.total.hom = (q b).left
    rw [Category.assoc, hη, Category.comp_id]
  obtain ⟨W, r, hbW, hW⟩ := relTorus_exists_open_relDim M A (q b₀)
  have hx : p.left (s b₀).underlying ∈ W := by
    rw [← Point.underlying_map, hsp]
    exact hbW
  obtain ⟨V, hv, coord, hcoord⟩ := exists_etaleCoordinateChart p W r (hW W le_rfl) _ hx
  obtain ⟨U, hbU, e, hsection, he⟩ :=
    exists_centeredEtaleSheet_atSection p q hq s hs hsp W V coord hcoord b₀ hv
  let bU : U := ⟨b₀, hbU⟩
  let qU (b : U) := q b
  let unit (b : U) :=
    SmoothPullbackCharts.ofSection qU b (toUnit (Over.mk (qU b).left) ≫ η[A.total])
  have hunit (b : U) :
      (⟨(b, s b), hsp b⟩ : AnalyticPullback p qU) = unit b :=
    Subtype.ext (Prod.ext rfl (Over.OverMorphism.ext rfl))
  have hu (b : U) : unit b ∈ e.source := by
    rw [← hunit b]
    exact hsection b
  have he' (z : AnalyticPullback p qU) (hz : z ∈ e.source) :
      z.1.2 ∈ Point.overOpen V ∧ e z = (z.1.1, fun i ↦
        Point.evaluate V (coord i) z.1.2 - Point.evaluate V (coord i) (unit z.1.1).1.2) := by
    rw [← hunit z.1.1]
    exact he z hz
  obtain ⟨U₀, hbU₀, m, c, S, L, e₀, hc, hS, hL, he₀, hzero, hmul⟩ :=
    exists_analytic_localMultiplication_in_etaleSheet M A q hq W V coord hcoord U bU e hu he'
  let q₀ (b : U₀) := qU b
  let b₁ : U₀ := ⟨bU, hbU₀⟩
  let E := Fin r → ℂ
  have hon (b : U₀) : (pointInPullback A q₀ b 1).1.2 = s b := by
    apply Over.OverMorphism.ext
    change (b1_fiber_complexPoints_group A (q₀ b) 1).left = (s b).left
    rw [map_one]
    rfl
  have he₀base (z : AnalyticPullback p q₀) (hz : z ∈ e₀.source) :
      (e₀ z).1 = z.1.1 := by
    obtain ⟨hj, hj'⟩ := he₀ z hz
    exact Subtype.ext ((congrArg Prod.fst hj').symm.trans (congrArg Prod.fst (he _ hj).2))
  have hcoords (z : AnalyticPullback p q₀) (hz : z ∈ e₀.source) :
      z.1.2 ∈ Point.overOpen V ∧ e₀ z = (z.1.1, fun i ↦
        Point.evaluate V (coord i) z.1.2 -
          Point.evaluate V (coord i) (pointInPullback A q₀ z.1.1 1).1.2) := by
    obtain ⟨hj, hj'⟩ := he₀ z hz
    obtain ⟨hv, h⟩ := he _ hj
    rw [hon]
    exact ⟨hv, Prod.ext (he₀base z hz) ((congrArg Prod.snd hj').symm.trans (congrArg Prod.snd h))⟩
  obtain ⟨frame, hnormal⟩ := exists_normalized_fibreExp_frame_of_etaleSheet A q₀
    (fun b ↦ hP b) W V coord hcoord e₀ (fun b ↦ (hzero b).1) hcoords
  obtain ⟨δ, T, hδ, hδS, hT, F, hF⟩ := exists_analytic_timeOne_of_verticalField L (c b₁) S hS hL
  obtain ⟨U₂, hb₂, ε, hε, _, _, hcomp⟩ :=
    fibreExp_eq_timeOne_on_pullback_window A q₀ (fun b ↦ hP b) e₀ frame hzero hnormal
      c hc b₁ L S δ T hδ hδS hT hL hmul F hF
  let Φ (a : (Fin m → ℂ) × E) := F (a, 1)
  have han : AnalyticAt ℂ Φ (c b₁, 0) :=
    hF.analytic_timeOne _ ⟨mem_ball_self hδ, mem_ball_self hδ⟩
  have hderiv : HasFDerivAt (fun v ↦ Φ (c b₁, v)) (ContinuousLinearMap.id ℂ E) 0 := by
    refine (hnormal b₁).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : E) hε] with v hv
    exact (congrArg Prod.snd (hcomp ⟨b₁, hb₂⟩ v hv).2).symm
  obtain ⟨U₃, hb₃, chart, hchartZero, hchartWindow, hchart, _⟩ :=
    exists_pullback_chart_of_analytic_vertical_map c hc b₁ Φ han hderiv
      ((U₂ : Set U₀) ×ˢ ball (0 : E) ε)
      (U₂.isOpen.prod isOpen_ball) ⟨hb₂, mem_ball_self hε⟩
  -- The time-one chart lands inside the sheet on the comparison window.
  let q₃ (b : U₃) := q₀ b
  let centre : U₃ := ⟨b₁, hb₃⟩
  obtain ⟨e₃, he₃⟩ := AnalyticPullback.exists_restrict_pullback_sheet p q₀ U₃ centre e₀
    he₀base (pointInPullback A q₃ centre 1)
  let exp₃ (w : U₃ × E) :=
    pointInPullback A q₃ w.1 (fibreExp A (q₃ w.1) (hP w.1) (frame w.1 w.2))
  let d := chart.trans e₃.symm
  have hd (w : U₃ × E) (hw : w ∈ chart.source) : w ∈ d.source ∧ d w = exp₃ w := by
    have hw' := hchartWindow w hw
    have hexp := hcomp ⟨w.1, hw'.1⟩ w.2 hw'.2
    have hz : exp₃ w ∈ e₃.source := (he₃ (exp₃ w)).1.mpr hexp.1
    have hxy := ((he₃ (exp₃ w)).2 hz).symm.trans hexp.2
    have hb : (e₃ (exp₃ w)).1 = w.1 :=
      Subtype.ext (congrArg (fun z : U₀ × E ↦ z.1) hxy)
    have hv : (e₃ (exp₃ w)).2 = Φ (c w.1, w.2) :=
      congrArg (fun z : U₀ × E ↦ z.2) hxy
    have hval : e₃ (exp₃ w) = chart w := by
      rw [← hchart hw]
      exact Prod.ext hb hv
    refine ⟨?_, ?_⟩
    · rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
      refine ⟨hw, ?_⟩
      change chart w ∈ e₃.target
      rw [← hval]
      exact e₃.map_source hz
    · rw [OpenPartialHomeomorph.trans_apply, ← hval]
      exact e₃.left_inv hz
  -- Identify the iterated window with an open subset of the original base.
  let j (b : U₃) : B := ((b.val : U₀).val : U).val
  have hj : IsOpenEmbedding j :=
    U.isOpen.isOpenEmbedding_subtypeVal.comp
      (U₀.isOpen.isOpenEmbedding_subtypeVal.comp U₃.isOpen.isOpenEmbedding_subtypeVal)
  let U' : Opens B := ⟨range j, hj.isOpen_range⟩
  let t : U₃ ≃ₜ U' := hj.isEmbedding.toHomeomorph
  have ht (b : U') : j (t.symm b) = b := congrArg Subtype.val (t.apply_symm_apply b)
  let g (b : U') : U₀ :=
    ⟨⟨b, ht b ▸ (t.symm b).val.val.property⟩, by
      have heq : (t.symm b).val.val = (⟨b, ht b ▸ (t.symm b).val.val.property⟩ : U) :=
        Subtype.ext (ht b)
      exact heq ▸ (t.symm b).val.property⟩
  have hg (b : U') : (t.symm b).val = g b := Subtype.ext (Subtype.ext (ht b))
  let q' (b : U') := q b
  let H := t.symm.prodCongr (Homeomorph.refl E)
  let P : PullbackPoints M A q₃ ≃ₜ PullbackPoints M A q' :=
    (t.prodCongr (Homeomorph.refl _)).subtype (fun _ ↦ Iff.rfl)
  let chart' := (H.transOpenPartialHomeomorph d).transHomeomorph P
  refine ⟨U', ⟨centre, rfl⟩, r, fun b ↦ frame (g b), chart', ?_, ?_⟩
  · intro b
    exact (hd (H (b, 0)) (hchartZero (t.symm b))).1
  · intro w hw
    have hw' : H w ∈ chart.source := by
      change H w ∈ d.source at hw
      rw [OpenPartialHomeomorph.trans_source] at hw
      exact hw.1
    change _ = P (d (H w))
    rw [(hd (H w) hw').2]
    apply Subtype.ext
    refine Prod.ext (t.apply_symm_apply w.1).symm ?_
    let f (b : U₀) :=
      (pointInPullback A q₀ b (fibreExp A (q₀ b) (hP b) (frame b w.2))).1.2
    change f (g w.1) = f (t.symm w.1).val
    rw [hg]

#print axioms exists_local_fibreExp_zeroChart_aux

end HodgeLean.Foundations.Library.Families.RelativeTorusExponentialLocal
