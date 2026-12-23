module
-- shake: keep-all

public import HodgeLean.Foundations.Program.MovingLoopSegmentsDefs
import HodgeLean.Foundations.Program.PrymVariationFramesCover
import HodgeLean.Foundations.Program.PrymVariationFramesSlice

/-! Moving polygonal representatives for periods in fibred charts.
Implication from the holomorphic family atlas to a local chart-segment representation. -/

noncomputable section
open Set Filter Topology Metric
open scoped Manifold ContDiff
open HodgeLean.Foundations.Library.Families.HolomorphicCurveFamily
open HodgeLean.Foundations.Program.HolomorphicRelativeFrames

namespace HodgeLean.Foundations.Program.MovingLoopSegments

section FibreSliceContext
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

section FibreSlice

variable {B X : Type} [TopologicalSpace X] {β : B → E} {π : X → B}
  {C : B → Type} [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
  [∀ b, IsManifold 𝓘(ℂ, ℂ) ω (C b)] {e : ∀ b, C b ≃ₜ {x // π x = b}}
  (b : B)

private def fibreSlice (hβ : Function.Injective β)
    (φ : OpenPartialHomeomorph X (E × ℂ))
    (hfp : ∀ y ∈ φ.source, (φ y).1 = β (π y))
    (fallback : C b) (z : ℂ) : C b := by
  classical
  exact if hz : (β b, z) ∈ φ.target then
    (e b).symm ⟨φ.symm (β b, z), hβ (by
      rw [← hfp _ (φ.map_target hz), φ.right_inv hz])⟩
  else fallback

private theorem fibreSlice_val (hβ : Function.Injective β)
    (φ : OpenPartialHomeomorph X (E × ℂ))
    (hfp : ∀ y ∈ φ.source, (φ y).1 = β (π y))
    (fallback : C b) {z : ℂ} (hz : (β b, z) ∈ φ.target) :
    (e b (fibreSlice (e := e) b hβ φ hfp fallback z)).val = φ.symm (β b, z) := by
  classical
  simp only [fibreSlice, dif_pos hz, Homeomorph.apply_symm_apply]

private theorem fibreSlice_coord (hβ : Function.Injective β)
    (φ : OpenPartialHomeomorph X (E × ℂ))
    (hfp : ∀ y ∈ φ.source, (φ y).1 = β (π y))
    (fallback : C b) {z : ℂ} (hz : (β b, z) ∈ φ.target) :
    φ (e b (fibreSlice (e := e) b hβ φ hfp fallback z)).val = (β b, z) := by
  rw [fibreSlice_val b hβ φ hfp fallback hz, φ.right_inv hz]

private theorem continuousAt_fibreSlice (hβ : Function.Injective β)
    (φ : OpenPartialHomeomorph X (E × ℂ))
    (hfp : ∀ y ∈ φ.source, (φ y).1 = β (π y))
    (fallback : C b) {z : ℂ} (hz : (β b, z) ∈ φ.target) :
    ContinuousAt (fibreSlice (e := e) b hβ φ hfp fallback) z := by
  have htarget : ∀ᶠ z' in 𝓝 z, (β b, z') ∈ φ.target :=
    (continuous_const.prodMk continuous_id).continuousAt (φ.open_target.mem_nhds hz)
  let j := fibreSlice (e := e) b hβ φ hfp fallback
  let g : ℂ → {x // π x = b} := fun z' ↦ e b (j z')
  have hval : ContinuousAt (fun z' ↦ (g z').val) z := by
    have hchart : ContinuousAt (fun z' ↦ φ.symm (β b, z')) z :=
      (φ.continuousAt_symm hz).comp (continuous_const.prodMk continuous_id).continuousAt
    apply hchart.congr
    filter_upwards [htarget] with z' hz'
    exact (fibreSlice_val b hβ φ hfp fallback hz').symm
  have hf : ContinuousAt g z := by
    change Tendsto g (𝓝 z) (𝓝 (g z))
    exact tendsto_subtype_rng.2 hval
  simpa only [g, j, Function.comp_def, Homeomorph.symm_apply_apply] using
    (show ContinuousAt ((e b).symm ∘ g) z from (e b).symm.continuous.continuousAt.comp hf)

variable [ChartedSpace (E × ℂ) X] [IsManifold 𝓘(ℂ, E × ℂ) ω X]
  (hincl : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, E × ℂ) ω (fun x : C b ↦ (e b x).val))

include hincl

private theorem vertical_contMDiffAt
    {φ : OpenPartialHomeomorph X (E × ℂ)}
    (hφ : φ ∈ atlas (E × ℂ) X)
    (x : C b) (hx : (e b x).val ∈ φ.source) :
    ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x : C b ↦ (φ (e b x).val).2) x := by
  have h1 : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ω φ (e b x).val :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hφ) hx
  have h2 : ContMDiff 𝓘(ℂ, E × ℂ) 𝓘(ℂ, ℂ) ω (Prod.snd : E × ℂ → ℂ) :=
    contDiff_snd.contMDiff
  exact h2.contMDiffAt.comp x (h1.comp x (hincl x))

private theorem fibreSlice_contMDiffAt
    {φ : OpenPartialHomeomorph X (E × ℂ)}
    (hφ : φ ∈ atlas (E × ℂ) X)
    (hβ : Function.Injective β) (fallback : C b)
    (hfp : ∀ y ∈ φ.source, (φ y).1 = β (π y)) {z : ℂ} (hz : (β b, z) ∈ φ.target) :
    ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fibreSlice (e := e) b hβ φ hfp fallback) z := by
  let j : ℂ → C b := fibreSlice (e := e) b hβ φ hfp fallback
  let ψ : C b → ℂ := fun x ↦ (φ (e b x).val).2
  let x : C b := j z
  let y : OpenPartialHomeomorph (C b) ℂ := chartAt ℂ x
  have hxs : (e b x).val ∈ φ.source := by
    rw [fibreSlice_val b hβ φ hfp fallback hz]
    exact φ.map_target hz
  have hψx : ψ x = z := by
    simp only [ψ, x, j, fibreSlice_coord b hβ φ hfp fallback hz]
  have hyx : y x ∈ y.target := y.map_source (mem_chart_source ℂ x)
  have hysymm : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω y.symm (y x) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) hyx
  have hyy : y.symm (y x) = x := y.left_inv (mem_chart_source ℂ x)
  have hψ := vertical_contMDiffAt b hincl hφ x hxs
  have ha : AnalyticAt ℂ (ψ ∘ y.symm) (y x) := by
    have hψ' : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω ψ (y.symm (y x)) := by rw [hyy]; exact hψ
    have h := hψ'.comp (y x) hysymm
    exact h.contDiffAt.analyticAt
  have hopen : IsOpen {x' : C b | (e b x').val ∈ φ.source} :=
    φ.open_source.preimage (continuous_subtype_val.comp (e b).continuous)
  have hs : y.target ∩ y.symm ⁻¹' {x' : C b | (e b x').val ∈ φ.source} ∈ 𝓝 (y x) := by
    refine inter_mem (y.open_target.mem_nhds hyx) ?_
    refine (y.continuousAt_symm hyx).preimage_mem_nhds ?_
    rw [hyy]
    exact hopen.mem_nhds hxs
  have hinj : InjOn (ψ ∘ y.symm) (y.target ∩ y.symm ⁻¹' {x' : C b | (e b x').val ∈ φ.source}) := by
    intro p hp q hq hpq
    have hp' : (e b (y.symm p)).val ∈ φ.source := hp.2
    have hq' : (e b (y.symm q)).val ∈ φ.source := hq.2
    have e1 : φ (e b (y.symm p)).val = φ (e b (y.symm q)).val := by
      refine Prod.ext ?_ hpq
      rw [hfp _ hp', hfp _ hq', (e b (y.symm p)).property, (e b (y.symm q)).property]
    exact y.symm.injOn hp.1 hq.1 ((e b).injective (Subtype.ext (φ.injOn hp' hq' e1)))
  obtain ⟨loc, hex, hef⟩ :=
    RiemannRochTop_injective_analytic_local_homeomorph (ψ ∘ y.symm) (y x) ha _ hs hinj
  have hea : AnalyticAt ℂ loc (y x) := by rw [hef]; exact ha
  have hinv := RiemannRochTop_analytic_local_homeomorph_inverse loc (y x) hex hea
  have hez : loc (y x) = z := by
    rw [hef, Function.comp_apply, hyy, hψx]
  rw [hez] at hinv
  have hesymm : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω loc.symm z := hinv.contDiffAt.contMDiffAt
  have hez' : loc.symm z = y x := by rw [← hez]; exact loc.left_inv hex
  have hysymm' : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω y.symm (loc.symm z) := by rw [hez']; exact hysymm
  have hcomp : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (y.symm ∘ loc.symm) z := hysymm'.comp z hesymm
  have heq : j =ᶠ[𝓝 z] (y.symm ∘ loc.symm) := by
    have hjc := continuousAt_fibreSlice (e := e) b hβ φ hfp fallback hz
    have h1 : ∀ᶠ z' in 𝓝 z, j z' ∈ y.source :=
      hjc (y.open_source.mem_nhds (mem_chart_source ℂ x))
    have h2 : ∀ᶠ z' in 𝓝 z, y (j z') ∈ loc.source := by
      have : ContinuousAt (y ∘ j) z := (y.continuousAt (mem_chart_source ℂ x)).comp hjc
      exact this (loc.open_source.mem_nhds hex)
    have h3 : ∀ᶠ z' in 𝓝 z, (β b, z') ∈ φ.target :=
      ((continuous_const.prodMk continuous_id).tendsto z).eventually (φ.open_target.mem_nhds hz)
    filter_upwards [h1, h2, h3] with z' h1 h2 h3
    have he : loc (y (j z')) = z' := by
      rw [hef, Function.comp_apply, y.left_inv h1]
      simp only [ψ, j, fibreSlice_coord b hβ φ hfp fallback h3]
    have h4 : loc.symm z' = y (j z') := by
      conv_lhs => rw [← he]
      exact loc.left_inv h2
    change j z' = y.symm (loc.symm z')
    rw [h4, y.left_inv h1]

  exact hcomp.congr_of_eventuallyEq heq

private theorem fibreSlice_comp_contMDiff
    {φ : OpenPartialHomeomorph X (E × ℂ)}
    (hφ : φ ∈ atlas (E × ℂ) X)
    (hβ : Function.Injective β) (fallback : C b)
    (hfp : ∀ y ∈ φ.source, (φ y).1 = β (π y)) {w : ℝ → ℂ} (hw : ContDiff ℝ 1 w)
    (hwt : ∀ τ, (β b, w τ) ∈ φ.target) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 (fibreSlice (e := e) b hβ φ hfp fallback ∘ w) := fun τ ↦
  (show ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (fibreSlice (e := e) b hβ φ hfp fallback) (w τ) from
    (b3A_contMDiffWithinAt_real
      (fibreSlice_contMDiffAt b hincl hφ hβ fallback hfp (hwt τ))).of_le le_top).comp τ
    (hw.contMDiff τ)

private theorem fibreSlice_integrand
    {φ : OpenPartialHomeomorph X (E × ℂ)}
    (hφ : φ ∈ atlas (E × ℂ) X)
    (hβ : Function.Injective β) (fallback : C b)
    (hfp : ∀ y ∈ φ.source, (φ y).1 = β (π y))
    (θ : TangentBundle 𝓘(ℂ, ℂ) (C b) → ℂ)
    (A : E × ℂ → ℂ)
    (hθ : ∀ x : C b, (e b x).val ∈ φ.source →
      ∀ v : TangentSpace 𝓘(ℂ, ℂ) x, θ ⟨x, v⟩ = A (φ (e b x).val) * (show ℂ from
        mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
          (fun z : C b ↦ (φ (e b z).val).2) x v))
    {w : ℝ → ℂ} (hw : ContDiff ℝ 1 w) (hwt : ∀ τ, (β b, w τ) ∈ φ.target) (τ : ℝ) :
    b3A_integrand (E := ℂ) (C := C b) θ (fibreSlice (e := e) b hβ φ hfp fallback ∘ w) τ = A (β b, w τ) * deriv w τ := by
  let g : ℝ → C b := fibreSlice (e := e) b hβ φ hfp fallback ∘ w
  let ψ : C b → ℂ := fun z ↦ (φ (e b z).val).2
  have hg := fibreSlice_comp_contMDiff b hincl hφ hβ fallback hfp hw hwt
  have hx : (e b (g τ)).val ∈ φ.source := by
    simp only [g, Function.comp_apply, fibreSlice_val b hβ φ hfp fallback (hwt τ)]
    exact φ.map_target (hwt τ)
  have hφx : φ (e b (g τ)).val = (β b, w τ) := fibreSlice_coord b hβ φ hfp fallback (hwt τ)
  have hψ : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω ψ (g τ) :=
    vertical_contMDiffAt b hincl hφ (g τ) hx
  have hψR := b3A_mdifferentiableAt_real (hψ.mdifferentiableAt (by simp))
  have hψg : ψ ∘ g = w := by
    funext σ
    simp only [ψ, g, Function.comp_apply, fibreSlice_coord b hβ φ hfp fallback (hwt σ)]
  have hchain := mfderiv_comp_apply τ hψR.1 ((hg τ).mdifferentiableAt one_ne_zero) 1
  rw [hψg] at hchain
  have hcoe : b3A_integrand θ g τ = θ ⟨g τ, b3_velocity ℂ (C b) g τ⟩ := by
    rw [b3A_integrand]
  change b3A_integrand θ g τ = _
  rw [hcoe, hθ (g τ) hx, hφx]
  congr 1
  change mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ψ (g τ) (b3_velocity ℂ (C b) g τ) = deriv w τ
  have e1 := (hψR.2 (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) g τ 1)).symm
  have e2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) w τ 1 = deriv w τ := by rw [mfderiv_eq_fderiv]; rfl
  exact e1.trans (hchain.symm.trans e2)

private theorem fibreSlice_segment_integral
    {φ : OpenPartialHomeomorph X (E × ℂ)}
    (hφ : φ ∈ atlas (E × ℂ) X)
    (hβ : Function.Injective β) (fallback : C b)
    (hfp : ∀ y ∈ φ.source, (φ y).1 = β (π y))
    (θ : TangentBundle 𝓘(ℂ, ℂ) (C b) → ℂ)
    (A : E × ℂ → ℂ)
    (hθ : ∀ x : C b, (e b x).val ∈ φ.source →
      ∀ v : TangentSpace 𝓘(ℂ, ℂ) x, θ ⟨x, v⟩ = A (φ (e b x).val) * (show ℂ from
        mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
          (fun z : C b ↦ (φ (e b z).val).2) x v))
    (a c : ℂ) (hseg : ∀ s ∈ Icc (0 : ℝ) 1, (β b, a + (s : ℂ) * (c - a)) ∈ φ.target)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, ContinuousAt A (β b, a + (s : ℂ) * (c - a))) :
    b3_pathIntegral ℂ _ (fibreSlice (e := e) b hβ φ hfp fallback ∘ fun τ ↦ a + (b3A_step τ : ℂ) * (c - a)) θ =
      ∫ s in (0 : ℝ)..1, A (β b, a + (s : ℂ) * (c - a)) * (c - a) := by
  have hst : ∀ τ, b3A_step τ ∈ Icc (0 : ℝ) 1 := fun τ ↦
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hd : Differentiable ℝ b3A_step := b3A_step_contDiff.differentiable one_ne_zero
  have hw : ContDiff ℝ 1 (fun τ ↦ a + (b3A_step τ : ℂ) * (c - a)) :=
    contDiff_const.add ((Complex.ofRealCLM.contDiff.comp b3A_step_contDiff).mul contDiff_const)
  have hwt : ∀ τ, (β b, a + (b3A_step τ : ℂ) * (c - a)) ∈ φ.target := fun τ ↦
    hseg _ (hst τ)
  have hderiv : ∀ τ, deriv (fun τ ↦ a + (b3A_step τ : ℂ) * (c - a)) τ =
      ((deriv b3A_step τ : ℝ) : ℂ) * (c - a) := by
    intro τ
    have h1 : HasDerivAt (fun τ ↦ a + (b3A_step τ : ℂ) * (c - a))
        (((deriv b3A_step τ : ℝ) : ℂ) * (c - a)) τ :=
      (((hd τ).hasDerivAt.ofReal_comp).mul_const (c - a)).const_add a
    exact h1.deriv
  unfold b3_pathIntegral
  change ∫ τ in (0 : ℝ)..1, b3A_integrand θ _ τ = _
  simp_rw [fibreSlice_integrand b hincl hφ hβ fallback hfp θ A hθ hw hwt, hderiv]
  set G : ℝ → ℂ := fun s ↦ A (β b, a + (s : ℂ) * (c - a)) * (c - a)
  have hrw : ∀ τ, A (β b, a + (b3A_step τ : ℂ) * (c - a)) * (((deriv b3A_step τ : ℝ) : ℂ) * (c - a)) =
      deriv b3A_step τ • (G ∘ b3A_step) τ := by
    intro τ
    simp only [G, Function.comp_apply, Complex.real_smul]
    ring
  simp_rw [hrw]
  have h0 : b3A_step 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  have h1 : b3A_step 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  rw [intervalIntegral.integral_deriv_smul_comp' (fun τ _ ↦ (hd τ).hasDerivAt)
    (b3A_step_contDiff.continuous_deriv le_rfl).continuousOn, h0, h1]
  rintro _ ⟨τ, -, rfl⟩
  have hc : ContinuousAt (fun s : ℝ ↦ (β b, a + (s : ℂ) * (c - a))) (b3A_step τ) := by
    fun_prop
  have h2 : ContinuousAt (A ∘ fun s : ℝ ↦ (β b, a + (s : ℂ) * (c - a))) (b3A_step τ) :=
    ContinuousAt.comp (g := A) (hA _ (hst τ)) hc
  exact (h2.mul continuousAt_const).continuousWithinAt

end FibreSlice

end FibreSliceContext

section PolygonConstruction

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
/-- Periodic subdivision of a fibre loop by fibred coordinate balls.
This uses the same polygonal construction as `b63e_Cover`, with an arbitrary base projection
and a total space that need not be a product. -/
private structure MovingLoopCover (E X : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] where
  atlasSet : Set (OpenPartialHomeomorph X (E × ℂ))
  project : X → E
  centre : E
  loop : ℝ → X
  N : ℕ
  pos : 0 < N
  φ : ℤ → OpenPartialHomeomorph X (E × ℂ)
  mem_atlas : ∀ k, φ k ∈ atlasSet
  fp : ∀ k, ∀ y ∈ (φ k).source, (φ k y).1 = project y
  chartBall : ℤ → Set (E × ℂ)
  open_ball : ∀ k, IsOpen (chartBall k)
  convex_ball : ∀ k, Convex ℝ (chartBall k)
  φ_add : ∀ k, φ (k + N) = φ k
  ball_add : ∀ k, chartBall (k + N) = chartBall k
  ball_sub : ∀ k, chartBall k ⊆ (φ k).target
  mem : ∀ k : ℤ, ∀ τ ∈ Icc (0 : ℝ) 1, loop ((k + τ) / N) ∈ (φ k).source ∧
    φ k (loop ((k + τ) / N)) ∈ chartBall k
  fib : ∀ τ, project (loop τ) = centre
  per : Function.Periodic loop 1
  cont : Continuous loop

namespace MovingLoopCover

variable {X : Type} [TopologicalSpace X] (K : MovingLoopCover E X)

/-- The vertical coordinate of the `k`-th vertex in the `k`-th chart. -/
private def a (k : ℤ) : ℂ := (K.φ k (K.loop (k / K.N))).2

/-- The `k`-th vertex over the parameter `u`. -/
private def v (k : ℤ) (u : E) : X := (K.φ k).symm (u, K.a k)

/-- The vertical coordinate of the `(k + 1)`-st vertex in the `k`-th chart. -/
private def bb (k : ℤ) (u : E) : ℂ := (K.φ k (K.v (k + 1) u)).2

/-- The `k`-th chart segment in vertical coordinates. -/
private def w (k : ℤ) (u : E) (τ : ℝ) : ℂ :=
  K.a k + (b3A_step τ : ℂ) * (K.bb k u - K.a k)

/-- The `k`-th chart segment in the total space. -/
private def seg (k : ℤ) (u : E) (τ : ℝ) : X := (K.φ k).symm (u, K.w k u τ)

/-- The parameters over which the vertices and segments stay in the chart balls. -/
private def cond (u : E) (k : ℤ) : Prop :=
  let next : X := K.v (k + 1) u
  let source : Set X := (K.φ k).source
  let startPoint : E × ℂ := (u, K.a k)
  let endPoint : E × ℂ := (u, K.bb k u)
  startPoint ∈ K.chartBall k ∧ next ∈ source ∧ endPoint ∈ K.chartBall k

include K

private theorem Γ_add (k : ℤ) (τ : ℝ) : K.loop ((((k + K.N : ℤ) : ℝ) + τ) / K.N) = K.loop ((k + τ) / K.N) := by
  have hN : (K.N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 K.pos.ne'
  have : (((k + K.N : ℤ) : ℝ) + τ) / K.N = (k + τ) / K.N + 1 := by
    push_cast; field_simp; ring
  rw [this, K.per]

private theorem a_add (k : ℤ) : K.a (k + K.N) = K.a k := by
  have h : K.loop (((k + K.N : ℤ) : ℝ) / (K.N : ℝ)) = K.loop ((k : ℝ) / (K.N : ℝ)) := by
    simpa only [add_zero] using K.Γ_add k (0 : ℝ)
  simp only [a, K.φ_add, h]

private theorem v_add (k : ℤ) (u : E) : K.v (k + K.N) u = K.v k u := by
  simp only [v, K.φ_add, K.a_add]

private theorem bb_add (k : ℤ) (u : E) : K.bb (k + K.N) u = K.bb k u := by
  simp only [bb, K.φ_add, add_right_comm k (K.N : ℤ) 1, K.v_add]

private theorem w_add (k : ℤ) (u : E) : K.w (k + K.N) u = K.w k u := by
  funext τ
  simp only [w, K.a_add, K.bb_add]

private theorem cond_add (u : E) (k : ℤ) : K.cond u (k + K.N) = K.cond u k := by
  simp only [cond, K.a_add, K.ball_add, K.φ_add, K.bb_add, add_right_comm k (K.N : ℤ) 1,
    K.v_add]

private theorem cond_iff (u : E) :
    (∀ k : ℤ, K.cond u k) ↔ ∀ k ∈ Finset.range K.N, K.cond u (k : ℤ) := by
  refine ⟨fun h k _ ↦ h (k : ℤ), fun h k ↦ ?_⟩
  rw [b63e_int_periodic_emod (K.cond u) K.N (K.cond_add u) k]
  have h0 : 0 ≤ k % (K.N : ℤ) := Int.emod_nonneg k (by exact_mod_cast K.pos.ne')
  have h1 : k % (K.N : ℤ) < K.N := Int.emod_lt_of_pos k (by exact_mod_cast K.pos)
  have := h (k % (K.N : ℤ)).toNat (Finset.mem_range.2 (by omega))
  rwa [Int.toNat_of_nonneg h0] at this

private theorem mem_zero (k : ℤ) : K.loop (k / K.N) ∈ (K.φ k).source ∧
    K.φ k (K.loop (k / K.N)) ∈ K.chartBall k := by
  have := K.mem k 0 ⟨le_rfl, zero_le_one⟩
  rw [add_zero] at this
  exact this

private theorem mem_one (k : ℤ) : K.loop ((k + 1) / K.N) ∈ (K.φ k).source ∧
    K.φ k (K.loop ((k + 1) / K.N)) ∈ K.chartBall k :=
  K.mem k 1 ⟨zero_le_one, le_rfl⟩

private theorem φ_Γ (k : ℤ) : K.φ k (K.loop (k / K.N)) = (K.centre, K.a k) := by
  refine Prod.ext ?_ rfl
  rw [K.fp k _ (K.mem_zero k).1, K.fib]

private theorem v_u₀ (k : ℤ) : K.v k K.centre = K.loop (k / K.N) := by
  rw [v, ← K.φ_Γ k]
  exact (K.φ k).left_inv (K.mem_zero k).1

private theorem φ_Γ_one (k : ℤ) : K.φ k (K.loop ((k + 1) / K.N)) = (K.centre, K.bb k K.centre) := by
  have hv : K.v (k + 1) K.centre = K.loop ((k + 1) / K.N) := by
    rw [K.v_u₀]; push_cast; rfl
  refine Prod.ext ?_ ?_
  · rw [K.fp k _ (K.mem_one k).1, K.fib]
  · rw [bb, hv]

private theorem cond_u₀ (k : ℤ) : K.cond K.centre k := by
  have hv : K.v (k + 1) K.centre = K.loop ((k + 1) / K.N) := by
    rw [K.v_u₀]; push_cast; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [← K.φ_Γ k]; exact (K.mem_zero k).2
  · rw [hv]; exact (K.mem_one k).1
  · rw [← K.φ_Γ_one k]; exact (K.mem_one k).2

private theorem continuousAt_v (k : ℤ) {u : E} (hu : (u, K.a k) ∈ K.chartBall k) :
    ContinuousAt (K.v k) u :=
  ContinuousAt.comp (g := (K.φ k).symm) (f := fun u' : E ↦ (u', K.a k))
    ((K.φ k).continuousAt_symm (K.ball_sub k hu))
    (continuous_id.prodMk continuous_const).continuousAt

private theorem continuousAt_bb (k : ℤ) {u : E} (hu : K.cond u (k + 1))
    (hu' : K.cond u k) : ContinuousAt (K.bb k) u :=
  continuous_snd.continuousAt.comp
    (((K.φ k).continuousAt hu'.2.1).comp (K.continuousAt_v (k + 1) hu.1))

private theorem cond_nhds : ∀ᶠ u in 𝓝 K.centre, ∀ k, K.cond u k := by
  have hk : ∀ k : ℤ, ∀ᶠ u in 𝓝 K.centre, K.cond u k := by
    intro k
    have h0 := K.cond_u₀ k
    have h1 := K.cond_u₀ (k + 1)
    have hc1 : ∀ᶠ u in 𝓝 K.centre, (u, K.a k) ∈ K.chartBall k :=
      ((continuous_id.prodMk continuous_const).tendsto K.centre).eventually ((K.open_ball k).mem_nhds h0.1)
    have hc2 : ∀ᶠ u in 𝓝 K.centre, K.v (k + 1) u ∈ (K.φ k).source :=
      (K.continuousAt_v (k + 1) h1.1) ((K.φ k).open_source.mem_nhds h0.2.1)
    have hc3 : ∀ᶠ u in 𝓝 K.centre, (u, K.bb k u) ∈ K.chartBall k :=
      (continuous_id.continuousAt.prodMk (K.continuousAt_bb k h1 h0))
        ((K.open_ball k).mem_nhds h0.2.2)
    filter_upwards [hc1, hc2, hc3] with u h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have := (Finset.eventually_all (Finset.range K.N)).2 (fun k _ ↦ hk k)
  filter_upwards [this] with u hu
  exact (K.cond_iff u).2 hu

section Good

variable {u : E} (hu : ∀ k, K.cond u k)
include hu

private theorem segment_mem (k : ℤ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (u, K.a k + (s : ℂ) * (K.bb k u - K.a k)) ∈ K.chartBall k := by
  have h := (K.convex_ball k).add_smul_sub_mem (hu k).1 (hu k).2.2 hs
  convert h using 1
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, sub_self, smul_zero, add_zero]
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, Complex.real_smul]

private theorem w_mem (k : ℤ) (τ : ℝ) : (u, K.w k u τ) ∈ K.chartBall k :=
  K.segment_mem hu k ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem v_fib (k : ℤ) : K.project (K.v k u) = u := by
  have hmem := K.ball_sub k (hu k).1
  show K.project ((K.φ k).symm (u, K.a k)) = u
  rw [← K.fp k _ ((K.φ k).map_target hmem), (K.φ k).right_inv hmem]

private theorem φ_v (k : ℤ) : K.φ k (K.v (k + 1) u) = (u, K.bb k u) := by
  refine Prod.ext ?_ rfl
  rw [K.fp k _ (hu k).2.1, K.v_fib hu]

omit hu in
private theorem w_zero (k : ℤ) {τ : ℝ} (hτ : τ ≤ 1 / 3) : K.w k u τ = K.a k := by
  have : b3A_step τ = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  simp only [w, this, Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_one,
    one_mul, add_sub_cancel]

omit hu in
private theorem w_one (k : ℤ) {τ : ℝ} (hτ : 2 / 3 ≤ τ) : K.w k u τ = K.bb k u := by
  have : b3A_step τ = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  simp only [w, this, Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_one,
    one_mul, add_sub_cancel]

omit hu in
private theorem seg_zero (k : ℤ) {τ : ℝ} (hτ : τ ≤ 1 / 3) : K.seg k u τ = K.v k u := by
  rw [seg, K.w_zero k hτ, v]

private theorem seg_one (k : ℤ) {τ : ℝ} (hτ : 2 / 3 ≤ τ) : K.seg k u τ = K.v (k + 1) u := by
  rw [seg, K.w_one k hτ, ← K.φ_v hu k]
  exact (K.φ k).left_inv (hu k).2.1

end Good

private theorem continuous_w_param (k : ℤ) {u : E} (hu : ∀ k, K.cond u k) (τ : ℝ) :
    ContinuousAt (fun p : E × ℝ ↦ (p.1, K.w k p.1 p.2)) (u, τ) := by
  have hbb : ContinuousAt (fun p : E × ℝ ↦ K.bb k p.1) (u, τ) :=
    ContinuousAt.comp (g := K.bb k) (f := Prod.fst)
      (K.continuousAt_bb k (hu (k + 1)) (hu k)) continuous_fst.continuousAt
  have hst : Continuous fun p : E × ℝ ↦ ((b3A_step p.2 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (b3A_step_contDiff.continuous.comp continuous_snd)
  exact continuous_fst.continuousAt.prodMk
    (continuousAt_const.add (hst.continuousAt.mul (hbb.sub continuousAt_const)))

private theorem continuousAt_seg (k : ℤ) {u : E} (hu : ∀ k, K.cond u k) (τ : ℝ) :
    ContinuousAt (fun p : E × ℝ ↦ K.seg k p.1 p.2) (u, τ) :=
  ContinuousAt.comp (g := (K.φ k).symm) (f := fun p : E × ℝ ↦ (p.1, K.w k p.1 p.2))
    ((K.φ k).continuousAt_symm (K.ball_sub k (K.w_mem hu k τ))) (K.continuous_w_param k hu τ)

private theorem seg_match {u : E} (hu : ∀ k, K.cond u k) (k : ℤ) :
    K.seg k u 1 = K.seg (k + 1) u 0 := by
  rw [K.seg_one hu k (by norm_num), K.seg_zero (k + 1) (by norm_num)]

/-- The moving polygonal loop over `u`, with arcs indexed by the integers. -/
private def floorLoop (u : E) (t : ℝ) : X := K.seg ⌊t⌋ u (Int.fract t)

private theorem continuous_param (S : Set E) (hS : ∀ u ∈ S, ∀ k, K.cond u k) :
    Continuous (fun p : S × ℝ ↦ K.floorLoop p.1.val ((K.N : ℝ) * p.2)) := by
  have hG (k : ℤ) : Continuous (fun p : S × ℝ ↦ K.seg k p.1.val p.2) := by
    let coords : S × ℝ → E × ℝ := fun p ↦ (p.1.val, p.2)
    let segment : E × ℝ → X := fun p ↦ K.seg k p.1 p.2
    have hcoords : Continuous coords :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    have hsegment (p : S × ℝ) : ContinuousAt segment (coords p) :=
      K.continuousAt_seg k (hS p.1.val p.1.property) p.2
    change Continuous (segment ∘ coords)
    exact continuous_iff_continuousAt.2 fun p ↦
      ContinuousAt.comp (g := segment) (f := coords) (hsegment p) hcoords.continuousAt
  have h := b3Rest_continuous_floor (fun k (u : S) τ ↦ K.seg k u.val τ)
    (fun k ↦ (hG k).continuousOn) (fun k u ↦ K.seg_match (hS u u.property) k)
  exact h.comp (continuous_fst.prodMk (continuous_const.mul continuous_snd))

/-- The straight-line homotopy, in the `k`-th chart, from the `k`-th arc of the loop to the `k`-th
segment over `K.centre`. -/
private def piece (k : ℤ) (l : unitInterval) (τ : ℝ) : X :=
  (K.φ k).symm ((1 - (l : ℝ)) • K.φ k (K.loop ((k + τ) / K.N)) + (l : ℝ) • (K.centre, K.w k K.centre τ))

private theorem piece_zero (k : ℤ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    K.piece k 0 τ = K.loop ((k + τ) / K.N) := by
  simp only [piece, Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
  exact (K.φ k).left_inv (K.mem k τ hτ).1

private theorem piece_one (k : ℤ) (τ : ℝ) : K.piece k 1 τ = K.seg k K.centre τ := by
  simp only [piece, seg, Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]

private theorem piece_match (k : ℤ) (l : unitInterval) : K.piece k l 1 = K.piece (k + 1) l 0 := by
  have h1 : K.piece k l 1 = K.loop ((k + 1) / K.N) := by
    simp only [piece]
    rw [K.φ_Γ_one k, K.w_one k (by norm_num : (2 : ℝ) / 3 ≤ 1), ← add_smul, sub_add_cancel,
      one_smul, ← K.φ_Γ_one k]
    exact (K.φ k).left_inv (K.mem_one k).1
  have h2 : K.piece (k + 1) l 0 = K.loop ((k + 1) / K.N) := by
    simp only [piece, add_zero]
    have hΓ := K.φ_Γ (k + 1)
    push_cast at hΓ ⊢
    rw [hΓ, K.w_zero (k + 1) (by norm_num : (0 : ℝ) ≤ 1 / 3), ← add_smul, sub_add_cancel,
      one_smul, ← hΓ]
    exact (K.φ (k + 1)).left_inv (by have := (K.mem_zero (k + 1)).1; push_cast at this; exact this)
  rw [h1, h2]

private theorem piece_add (k : ℤ) : K.piece (k + K.N) = K.piece k := by
  funext l τ
  simp only [piece, K.φ_add, K.Γ_add, K.w_add]

private theorem continuousOn_piece (k : ℤ) :
    ContinuousOn (fun p : unitInterval × ℝ ↦ K.piece k p.1 p.2) (univ ×ˢ Icc 0 1) := by
  have hu := K.cond_u₀
  have hP : ContinuousOn (fun p : unitInterval × ℝ ↦ K.φ k (K.loop ((k + p.2) / K.N)))
      (univ ×ˢ Icc 0 1) := by
    refine (K.φ k).continuousOn.comp
      (K.cont.comp ((continuous_const.add continuous_snd).div_const _)).continuousOn ?_
    rintro ⟨l, τ⟩ ⟨-, hτ⟩
    exact (K.mem k τ hτ).1
  have hs : Continuous fun p : unitInterval × ℝ ↦ (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hw : Continuous fun p : unitInterval × ℝ ↦ ((K.centre, K.w k K.centre p.2) : E × ℂ) := by
    refine continuous_const.prodMk (continuous_const.add ?_)
    exact (Complex.continuous_ofReal.comp (b3A_step_contDiff.continuous.comp continuous_snd)).mul
      continuous_const
  have hg : ContinuousOn (fun p : unitInterval × ℝ ↦
      (1 - (p.1 : ℝ)) • K.φ k (K.loop ((k + p.2) / K.N)) + (p.1 : ℝ) • (K.centre, K.w k K.centre p.2))
      (univ ×ˢ Icc 0 1) :=
    ((continuous_const.sub hs).continuousOn.smul hP).add (hs.smul hw).continuousOn
  refine (K.φ k).continuousOn_symm.comp hg ?_
  rintro ⟨l, τ⟩ ⟨-, hτ⟩
  apply K.ball_sub k
  exact K.convex_ball k (K.mem k τ hτ).2 (K.w_mem hu k τ) (sub_nonneg.2 l.2.2) l.2.1 (by ring)

/-- The homotopy from the loop over `K.centre` to the polygonal loop over `K.centre`. -/
private def hom (p : unitInterval × ℝ) : X :=
  K.piece ⌊(K.N : ℝ) * p.2⌋ p.1 (Int.fract ((K.N : ℝ) * p.2))

private theorem continuous_hom : Continuous K.hom := by
  have h := b3Rest_continuous_floor K.piece K.continuousOn_piece K.piece_match
  exact h.comp (continuous_fst.prodMk (continuous_const.mul continuous_snd))

private theorem hom_periodic (l : unitInterval) : Function.Periodic (fun t ↦ K.hom (l, t)) 1 := by
  intro t
  simp only [hom, mul_add, mul_one]
  rw [Int.floor_add_natCast, Int.fract_add_natCast, K.piece_add]

private theorem hom_zero (t : ℝ) : K.hom (0, t) = K.loop t := by
  have hN : (K.N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 K.pos.ne'
  simp only [hom]
  rw [K.piece_zero _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, Int.floor_add_fract]
  congr 1
  field_simp

private theorem hom_one (t : ℝ) : K.hom (1, t) = K.floorLoop K.centre ((K.N : ℝ) * t) := by
  simp only [hom, floorLoop, piece_one]


private theorem hom_project (p : unitInterval × ℝ) : K.project (K.hom p) = K.centre := by
  let k := ⌊(K.N : ℝ) * p.2⌋
  let τ := Int.fract ((K.N : ℝ) * p.2)
  have hτ : τ ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  let w := (1 - (p.1 : ℝ)) • K.φ k (K.loop ((k + τ) / K.N)) +
    (p.1 : ℝ) • (K.centre, K.w k K.centre τ)
  have hw : w ∈ (K.φ k).target :=
    K.ball_sub k (K.convex_ball k (K.mem k τ hτ).2 (K.w_mem K.cond_u₀ k τ)
      (sub_nonneg.2 p.1.2.2) p.1.2.1 (by ring))
  change K.project ((K.φ k).symm w) = K.centre
  rw [← K.fp k _ ((K.φ k).map_target hw), (K.φ k).right_inv hw]
  change (1 - (p.1 : ℝ)) • (K.φ k (K.loop ((k + τ) / K.N))).1 + (p.1 : ℝ) • K.centre = K.centre
  rw [K.fp k _ (K.mem k τ hτ).1, K.fib, ← add_smul, sub_add_cancel, one_smul]

end MovingLoopCover


end PolygonConstruction

public section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B X : Type} [TopologicalSpace B] [TopologicalSpace X] {β : B → E} {π : X → B}
    {C : B → Type} [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
    [∀ b, IsManifold 𝓘(ℂ, ℂ) ω (C b)]
    {e : ∀ b, C b ≃ₜ {x // π x = b}}

set_option maxHeartbeats 400000 in
theorem exists_polygon_aux [FiniteDimensional ℂ E] [∀ b, ConnectedSpace (C b)]
    (A : HolomorphicFamilyAtlas E β π C e) (hβ : Topology.IsOpenEmbedding β)
    {U : Set B} (hU : IsOpen U) {b₀ : B} (hb₀ : b₀ ∈ U)
    (γ : b3_SmoothLoop ℂ (C b₀)) :
    Nonempty (Polygon A U γ) := by
  classical
  letI := A.chart
  letI := A.manifold
  let P : ℝ → X := fun τ ↦ (e b₀ (γ.val τ)).val
  have hP : Continuous P :=
    continuous_subtype_val.comp ((e b₀).continuous.comp γ.2.2.continuous)
  have hper : Function.Periodic P 1 := fun τ ↦ congrArg (fun x ↦ (e b₀ x).val) (γ.2.1 τ)
  let charts : X → OpenPartialHomeomorph X (E × ℂ) := chartAt (E × ℂ)
  have hcharts (x : X) : x ∈ (charts x).source := mem_chart_source (E × ℂ) x
  obtain ⟨n, hn, x, r, hx, hr, hcover, hmem⟩ :=
    b63e_exists_chartCover charts hcharts P hP hper
  let K : MovingLoopCover E X :=
    { atlasSet := A.chart.atlas
      project := β ∘ π
      centre := β b₀
      loop := P
      N := n
      pos := hn
      φ := fun k ↦ charts (x k)
      mem_atlas := fun k ↦ chart_mem_atlas _ (x k)
      fp := fun k ↦ A.fibred _ (chart_mem_atlas _ (x k))
      chartBall := fun k ↦ Metric.ball (charts (x k) (x k)) (r k)
      open_ball := fun _ ↦ Metric.isOpen_ball
      convex_ball := fun k ↦ convex_ball (charts (x k) (x k)) (r k)
      φ_add := fun k ↦ congrArg charts (hx k)
      ball_add := fun k ↦ by rw [hx k, hr k]
      ball_sub := hcover
      mem := hmem
      fib := fun τ ↦ congrArg β (e b₀ (γ.val τ)).property
      per := hper
      cont := hP }
  have hβU : IsOpen (β '' U) := hβ.isOpenMap U hU
  have hbU : β b₀ ∈ β '' U := ⟨b₀, hb₀, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (K.cond_nhds.and (hβU.mem_nhds hbU))
  let S : Set E := ball (β b₀) ε
  let N := β ⁻¹' S
  have hN : IsOpen N := isOpen_ball.preimage hβ.continuous
  have hbN : b₀ ∈ N := mem_ball_self hε
  have hNU : N ⊆ U := by
    intro b hb
    obtain ⟨b', hb', heq⟩ := (hball (β b) hb).2
    exact hβ.injective heq ▸ hb'
  let fallback (b : B) : C b := Classical.choice (inferInstance : Nonempty (C b))
  let g (b : B) (k : ℤ) (τ : ℝ) : C b :=
    fibreSlice (e := e) b hβ.injective (K.φ k) (K.fp k) (fallback b) (K.w k (β b) τ)
  have hgv (b : B) (hb : b ∈ N) (k : ℤ) (τ : ℝ) :
      (e b (g b k τ)).val = K.seg k (β b) τ :=
    fibreSlice_val b hβ.injective _ _ _ (K.ball_sub k (K.w_mem (hball (β b) hb).1 k τ))
  have hgood (b : B) (hb : b ∈ N) (k : ℤ) :
      b3A_IsGoodPath (E := ℂ) (g b k) (g b k 0) (g b (k + 1) 0) := by
    have hc := (hball (β b) hb).1
    have hw : ContDiff ℝ 1 (K.w k (β b)) :=
      contDiff_const.add ((Complex.ofRealCLM.contDiff.comp b3A_step_contDiff).mul contDiff_const)
    refine ⟨fibreSlice_comp_contMDiff b (A.holomorphic_fibre b) (K.mem_atlas k)
      hβ.injective (fallback b) (K.fp k) hw (fun τ ↦ K.ball_sub k (K.w_mem hc k τ)), ?_, ?_⟩
    · filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 / 3 by norm_num)] with τ hτ
      simp only [g, K.w_zero k (le_of_lt hτ), K.w_zero k (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    · filter_upwards [Ioi_mem_nhds (show (2 / 3 : ℝ) < 1 by norm_num)] with τ hτ
      apply (e b).injective
      apply Subtype.ext
      rw [hgv b hb, hgv b hb, K.seg_one hc k (le_of_lt hτ), K.seg_zero (k + 1) (by norm_num)]
  let Δ (b : B) (hb : b ∈ N) : b3_SmoothLoop ℂ (C b) :=
    ⟨fun τ ↦ g b ⌊(K.N : ℝ) * τ⌋ (Int.fract ((K.N : ℝ) * τ)), by
      intro τ
      simp only [mul_add, mul_one]
      rw [Int.floor_add_natCast, Int.fract_add_natCast]
      simp only [g, K.φ_add, K.w_add], by
      have h := b3Rest_floorPath_contMDiff (g b) (fun k ↦ g b k 0) (hgood b hb)
      exact h.comp ((contDiff_const.mul contDiff_id).contMDiff)⟩
  let Γ (b : B) : b3_SmoothLoop ℂ (C b) :=
    if hb : b ∈ N then Δ b hb else b3_constLoop ℂ (C b) (fallback b)
  have hΓ (b : B) (hb : b ∈ N) (τ : ℝ) :
      (e b ((Γ b).val τ)).val = K.floorLoop (β b) ((K.N : ℝ) * τ) := by
    rw [show Γ b = Δ b hb from dif_pos hb]
    exact hgv b hb _ _
  have hbb (k : ℤ) : AnalyticAt ℂ (K.bb k) (β b₀) := by
    have hm₁ : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E × ℂ) ω
        (fun u : E ↦ (u, K.a (k + 1))) (β b₀) :=
      (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt
    have hm₂ : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ω
        (K.φ (k + 1)).symm (β b₀, K.a (k + 1)) :=
      contMDiffAt_symm_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas (K.mem_atlas (k + 1)))
        (K.ball_sub _ (K.cond_u₀ (k + 1)).1)
    have hm₃ : ContMDiffAt 𝓘(ℂ, E × ℂ) 𝓘(ℂ, E × ℂ) ω
        (K.φ k) (K.v (k + 1) (β b₀)) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (K.mem_atlas k))
        (K.cond_u₀ k).2.1
    have hg : AnalyticAt ℂ (fun u ↦ K.φ k (K.v (k + 1) u)) (β b₀) :=
      (hm₃.comp (β b₀) (hm₂.comp (β b₀) hm₁)).contDiffAt.analyticAt
    exact analyticAt_snd.comp hg
  refine ⟨{
    N := N
    open_N := hN
    centre_mem := hbN
    subset_U := hNU
    loops := Γ
    central_class := ?_
    continuous_loops := ?_
    count := K.N
    chart := fun i ↦ K.φ (i.val : ℤ)
    chart_mem := fun i ↦ K.mem_atlas (i.val : ℤ)
    start := fun i ↦ K.a (i.val : ℤ)
    finish := fun i ↦ K.bb (i.val : ℤ)
    analytic_finish := fun i ↦ hbb (i.val : ℤ)
    segment_target := fun b hb i _ ht ↦
      K.ball_sub _ (K.segment_mem (hball (β b) hb).1 (i.val : ℤ) ht)
    paths := fun b i ↦ g b (i.val : ℤ)
    path_eq := fun b hb i t ↦ hgv b hb (i.val : ℤ) t
    sum_paths := ?_ }⟩
  · let Hreal : unitInterval × ℝ → C b₀ :=
      fun p ↦ (e b₀).symm ⟨K.hom p, hβ.injective (K.hom_project p)⟩
    have hHreal : Continuous Hreal :=
      (e b₀).symm.continuous.comp (K.continuous_hom.subtype_mk _)
    have hp (l : unitInterval) : Function.Periodic (fun τ ↦ Hreal (l, τ)) 1 := by
      intro τ
      exact congrArg (e b₀).symm (Subtype.ext (K.hom_periodic l τ))
    let Hcircle : unitInterval × UnitAddCircle → C b₀ := fun q ↦ (hp q.1).lift q.2
    have hHcircle : Continuous Hcircle := by
      rw [← (IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk).continuous_comp_iff]
      exact hHreal
    let loop (δ : b3_SmoothLoop ℂ (C b₀)) : C(UnitAddCircle, C b₀) := ⟨δ.2.1.lift, by
      rw [← QuotientAddGroup.isOpenQuotientMap_mk.continuous_comp_iff]
      exact δ.2.2.continuous⟩
    let homotopy : ContinuousMap.Homotopy (loop γ) (loop (Γ b₀)) :=
      { toFun := Hcircle
        continuous_toFun := hHcircle
        map_zero_left := fun z ↦ by
          obtain ⟨τ, rfl⟩ := QuotientAddGroup.mk_surjective z
          change Hreal (0, τ) = γ.val τ
          apply (e b₀).injective
          apply Subtype.ext
          simpa only [Hreal, Homeomorph.apply_symm_apply] using K.hom_zero τ
        map_one_left := fun z ↦ by
          obtain ⟨τ, rfl⟩ := QuotientAddGroup.mk_surjective z
          change Hreal (1, τ) = (Γ b₀).val τ
          apply (e b₀).injective
          apply Subtype.ext
          simpa only [Hreal, Homeomorph.apply_symm_apply] using
            (K.hom_one τ).trans (hΓ b₀ hbN τ).symm }
    exact (b6m_integral_loopClass_homotopy homotopy).symm
  · let lift (p : ↑(N ×ˢ (univ : Set ℝ))) : S × ℝ :=
      (⟨β p.val.1, p.property.1⟩, p.val.2)
    have hlift : Continuous lift :=
      ((hβ.continuous.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val)
    rw [continuousOn_iff_continuous_domRestrict]
    exact ((K.continuous_param S (fun u hu ↦ (hball u hu).1)).comp hlift).congr
      (fun p ↦ (hΓ p.val.1 p.property.1 p.val.2).symm)
  · intro b hb form
    rw [show Γ b = Δ b hb from dif_pos hb]
    change b3_pathIntegral ℂ (C b)
      (fun t ↦ g b ⌊(K.N : ℝ) * t⌋ (Int.fract ((K.N : ℝ) * t))) form =
        ∑ i : Fin K.N, b3_pathIntegral ℂ (C b) (g b (i.val : ℤ)) form
    exact (b63e_floorLoop_pathIntegral form.property K.N (g b)
      (fun k ↦ g b k 0) (hgood b hb)).trans
        (Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ b3_pathIntegral ℂ (C b) (g b k) form) K.N).symm

theorem integrand_analytic_aux {A : HolomorphicFamilyAtlas E β π C e} (hβ : Topology.IsOpenEmbedding β)
    {U : Set B} (hU : IsOpen U) {b₀ : B} {γ : b3_SmoothLoop ℂ (C b₀)}
    (P : Polygon A U γ) (i : Fin P.count) (a : E × ℂ → ℂ)
    (ha : AnalyticOn ℂ a ((P.chart i).target ∩ Prod.fst ⁻¹' (β '' U))) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1,
      AnalyticAt ℂ (integrand a (P.start i) (P.finish i)) (β b₀, (s : ℂ)) := by
  intro t ht
  have hm := P.segment_target b₀ P.centre_mem i t ht
  have hbase : β b₀ ∈ β '' U := ⟨b₀, P.subset_U P.centre_mem, rfl⟩
  have hopen := (P.chart i).open_target.inter
    ((hβ.isOpenMap U hU).preimage continuous_fst)
  let z : E × ℂ := (β b₀, P.start i + (t : ℂ) * (P.finish i (β b₀) - P.start i))
  have hcoeff : AnalyticAt ℂ a z :=
    ha.analyticAt (hopen.mem_nhds ⟨hm, hbase⟩)
  have hfst : AnalyticAt ℂ (Prod.fst : E × ℂ → E) (β b₀, (t : ℂ)) := analyticAt_fst
  have hsnd : AnalyticAt ℂ (Prod.snd : E × ℂ → ℂ) (β b₀, (t : ℂ)) := analyticAt_snd
  have hfinish : AnalyticAt ℂ (fun q : E × ℂ ↦ P.finish i q.1) (β b₀, (t : ℂ)) :=
    (P.analytic_finish i).comp_of_eq hfst rfl
  have hw : AnalyticAt ℂ (fun q : E × ℂ ↦ P.finish i q.1 - P.start i)
      (β b₀, (t : ℂ)) :=
    hfinish.sub analyticAt_const
  have hpoint : AnalyticAt ℂ
      (fun q : E × ℂ ↦ (q.1, P.start i + q.2 * (P.finish i q.1 - P.start i)))
      (β b₀, (t : ℂ)) :=
    hfst.prod (analyticAt_const.add (hsnd.mul hw))
  have hleft : AnalyticAt ℂ
      (fun q : E × ℂ ↦ a (q.1, P.start i + q.2 * (P.finish i q.1 - P.start i)))
      (β b₀, (t : ℂ)) :=
    hcoeff.comp_of_eq hpoint rfl
  exact hleft.mul hw

theorem segment_period_aux {A : HolomorphicFamilyAtlas E β π C e} (hβ : Topology.IsOpenEmbedding β)
    {U : Set B} (hU : IsOpen U) {b₀ : B} {γ : b3_SmoothLoop ℂ (C b₀)}
    (P : Polygon A U γ) (θ : relForm A U) (i : Fin P.count) (a : E × ℂ → ℂ)
    (ha : AnalyticOn ℂ a ((P.chart i).target ∩ Prod.fst ⁻¹' (β '' U)))
    (hθ : ∀ b ∈ U, ∀ x : C b, (e b x).val ∈ (P.chart i).source →
      ∀ v : TangentSpace 𝓘(ℂ, ℂ) x, θ.val b ⟨x, v⟩ = a (P.chart i (e b x).val) *
        (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
          (fun y : C b ↦ (P.chart i (e b y).val).2) x v)) :
    ∀ b ∈ P.N, b3_pathIntegral ℂ (C b) (P.paths b i) (θ.val b) =
      ∫ t in (0 : ℝ)..1, integrand a (P.start i) (P.finish i) (β b, (t : ℂ)) := by
  intro b hb
  let φ := P.chart i
  let start := P.start i
  let finish := P.finish i (β b)
  let fallback := P.paths b i 0
  have htarget (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : (β b, start + (t : ℂ) * (finish - start)) ∈ φ.target :=
    P.segment_target b hb i t ht
  letI := A.chart
  letI := A.manifold
  have hpath : P.paths b i =
      fibreSlice (e := e) b hβ.injective φ (A.fibred φ (P.chart_mem i)) fallback ∘
        fun t ↦ start + (b3A_step t : ℂ) * (finish - start) := by
    funext t
    apply (e b).injective
    apply Subtype.ext
    exact (P.path_eq b hb i t).trans
      (fibreSlice_val b hβ.injective φ (A.fibred φ (P.chart_mem i)) fallback
        (htarget (b3A_step t)
          ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)).symm
  rw [hpath]
  exact fibreSlice_segment_integral b (A.holomorphic_fibre b) (P.chart_mem i)
    hβ.injective fallback (A.fibred φ (P.chart_mem i)) (θ.val b) a
    (hθ b (P.subset_U hb)) start finish htarget (fun t ht ↦
      (ha.analyticAt (((P.chart i).open_target.inter
        ((hβ.isOpenMap U hU).preimage continuous_fst)).mem_nhds
          ⟨htarget t ht, b, P.subset_U hb, rfl⟩)).continuousAt)

#print axioms exists_polygon_aux
#print axioms integrand_analytic_aux
#print axioms segment_period_aux

end

end HodgeLean.Foundations.Program.MovingLoopSegments
