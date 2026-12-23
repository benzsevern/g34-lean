module

public import HodgeLean.Foundations.Program.RelativeFrameChartsDefs
public import HodgeLean.Foundations.Program.RelativeFrameChartsLocal
public import HodgeLean.Foundations.Program.RelativeFrameOperator
public import HodgeLean.Foundations.Library.Mathlib.FredholmAnalytic

@[expose] public section

/-! # Relative frames in atlas charts: lemmas for the C12 proofs
Analyticity in the atlas charts of the product total, vertical derivatives and the vertical chain
rule on a fibre, joint analyticity of evaluation, and piece independence in a chart of the product.
The fibre-local lemmas (chain rule for chart differentials, chart transitions, the root map on the
annulus, outer compatibility, kernel coefficients) are in `RelativeFrameChartsLocal`.
-/

noncomputable section
open Set Manifold Filter Topology
open scoped ContDiff BoundedContinuousFunction
namespace HodgeLean.Foundations.Program

/-- A function analytic on an open set of the total space is analytic in every atlas chart. -/
theorem rf5_chart_analyticOnNhd {b : Fin 10 → ℂ} {C : Type} [TopologicalSpace C]
    [ChartedSpace ((Fin 10 → ℂ) × ℂ) (b6t_polydisc b × C)]
    [IsManifold 𝓘(ℂ, (Fin 10 → ℂ) × ℂ) ω (b6t_polydisc b × C)]
    {φ : OpenPartialHomeomorph (b6t_polydisc b × C) ((Fin 10 → ℂ) × ℂ)}
    (hφ : φ ∈ atlas ((Fin 10 → ℂ) × ℂ) (b6t_polydisc b × C))
    {G : b6t_polydisc b × C → ℂ} {A : Set (b6t_polydisc b × C)} (hA : IsOpen A)
    (hG : ContMDiffOn 𝓘(ℂ, (Fin 10 → ℂ) × ℂ) 𝓘(ℂ, ℂ) ω G A) :
    AnalyticOnNhd ℂ (G ∘ φ.symm) (φ.target ∩ φ.symm ⁻¹' A) := by
  intro p hp
  have h := (hG.contMDiffAt (hA.mem_nhds hp.2)).comp p
    (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hφ) hp.1)
  exact (contMDiffAt_iff_contDiffAt.mp h).analyticAt

/-- The vertical derivative `∂_z` of a function analytic near a point of `(Fin 10 → ℂ) × ℂ` is
analytic there. -/
theorem rf5_vertical_analyticAt {f : (Fin 10 → ℂ) × ℂ → ℂ} {p : (Fin 10 → ℂ) × ℂ}
    (hf : AnalyticAt ℂ f p) :
    AnalyticAt ℂ (fun q ↦ fderiv ℂ f q ((0 : Fin 10 → ℂ), (1 : ℂ))) p :=
  (ContinuousLinearMap.apply ℂ ℂ ((0 : Fin 10 → ℂ), (1 : ℂ))).analyticAt _ |>.comp hf.fderiv

/-- Vertical chain rule on a fibre: the differential along the fibre at `t` of a function `G` of
the total space is its vertical derivative in the chart `φ` times the differential of the vertical
coordinate of `φ`. -/
theorem rf5_fibre_mfderiv {b : Fin 10 → ℂ} {C : Type} [TopologicalSpace C]
    {V : Set (Fin 10 → ℂ)} {hV : V ⊆ b6t_polydisc b}
    [ChartedSpace ((Fin 10 → ℂ) × ℂ) (b6t_polydisc b × C)]
    [IsManifold 𝓘(ℂ, (Fin 10 → ℂ) × ℂ) ω (b6t_polydisc b × C)]
    [∀ t : V, ChartedSpace ℂ (b63l_parameterFibre b C V hV t)]
    (t : V) (hincl : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, (Fin 10 → ℂ) × ℂ) ω
      (fun x : b63l_parameterFibre b C V hV t ↦ x.val))
    {φ : OpenPartialHomeomorph (b6t_polydisc b × C) ((Fin 10 → ℂ) × ℂ)}
    (hφ : φ ∈ atlas ((Fin 10 → ℂ) × ℂ) (b6t_polydisc b × C))
    (hp : ∀ y ∈ φ.source, (φ y).1 = y.1.val)
    {G : b6t_polydisc b × C → ℂ} {y : b63l_parameterFibre b C V hV t} (hy : y.val ∈ φ.source)
    (hG : AnalyticAt ℂ (G ∘ φ.symm) (φ y.val))
    {g : b63l_parameterFibre b C V hV t → ℂ} (hg : g =ᶠ[𝓝 y] fun z ↦ G z.val)
    (v : TangentSpace 𝓘(ℂ, ℂ) y) :
    (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) g y v) =
      fderiv ℂ (G ∘ φ.symm) (φ y.val) ((0 : Fin 10 → ℂ), (1 : ℂ)) * (show ℂ from
        mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun z : b63l_parameterFibre b C V hV t ↦ (φ z.val).2) y v) := by
  have hfib : ∀ z : b63l_parameterFibre b C V hV t, z.val ∈ φ.source →
      ((t.val, (φ z.val).2) : (Fin 10 → ℂ) × ℂ) = φ z.val := by
    intro z hz
    refine Prod.ext ?_ rfl
    rw [hp _ hz]
    exact (congrArg Subtype.val z.property).symm
  have hψ : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
      (fun z : b63l_parameterFibre b C V hV t ↦ (φ z.val).2) y := by
    have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
        (fun z : b63l_parameterFibre b C V hV t ↦ (φ z.val).2) y :=
      (contDiff_snd.contMDiff.contMDiffAt).comp y
        ((contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hφ) hy).comp y
          hincl.contMDiffAt)
    exact h1.mdifferentiableAt (by simp)
  have hpr : HasDerivAt (fun s : ℂ ↦ ((t.val, s) : (Fin 10 → ℂ) × ℂ))
      ((0 : Fin 10 → ℂ), (1 : ℂ)) (φ y.val).2 :=
    (hasDerivAt_const _ t.val).prodMk (hasDerivAt_id _)
  have hd : HasDerivAt (fun s : ℂ ↦ (G ∘ φ.symm) (t.val, s))
      (fderiv ℂ (G ∘ φ.symm) (φ y.val) ((0 : Fin 10 → ℂ), (1 : ℂ))) (φ y.val).2 := by
    have h2 := hG.differentiableAt.hasFDerivAt
    rw [← hfib y hy] at h2
    have h3 := h2.comp_hasDerivAt (φ y.val).2 hpr
    rw [hfib y hy] at h3
    exact h3
  have hev : g =ᶠ[𝓝 y] (fun s : ℂ ↦ (G ∘ φ.symm) (t.val, s)) ∘
      (fun z : b63l_parameterFibre b C V hV t ↦ (φ z.val).2) := by
    filter_upwards [hg, continuous_subtype_val.continuousAt.preimage_mem_nhds
      (φ.open_source.mem_nhds hy)] with z hz hzs
    rw [hz]
    simp only [Function.comp, hfib z hzs, φ.left_inv hzs]
  rw [rf5_mfderiv_comp_apply hψ hd.differentiableAt hev v, hd.deriv]

/-- Joint analyticity of the evaluation of an analytic family of bounded holomorphic functions,
in the form of `rf4_extendBdd`. -/
theorem rf5_extendBdd_analyticAt {U : Set ℂ} (hU : IsOpen U) {W : Set (Fin 10 → ℂ)}
    (hW : IsOpen W) {e : (Fin 10 → ℂ) → b63r_bddHol U} (he : AnalyticOnNhd ℂ e W)
    {s : Fin 10 → ℂ} {z : ℂ} (hs : s ∈ W) (hz : z ∈ U) :
    AnalyticAt ℂ (fun q : (Fin 10 → ℂ) × ℂ ↦ rf4_extendBdd (e q.1) q.2) (s, z) := by
  classical
  have h := b63r_eval_analytic hU W hW e he (s, z) ⟨hs, hz⟩
  refine h.congr (Filter.Eventually.of_forall fun q ↦ ?_)
  simp only [rf4_extendBdd]


/-- A fibre point in a fibre-preserving chart has first chart coordinate its parameter. -/
theorem rf5_fibre_fst {b : Fin 10 → ℂ} {C : Type} [TopologicalSpace C]
    {V : Set (Fin 10 → ℂ)} {hV : V ⊆ b6t_polydisc b}
    [ChartedSpace ((Fin 10 → ℂ) × ℂ) (b6t_polydisc b × C)]
    {φ : OpenPartialHomeomorph (b6t_polydisc b × C) ((Fin 10 → ℂ) × ℂ)}
    (hp : ∀ y ∈ φ.source, (φ y).1 = y.1.val) {t : V} (y : b63l_parameterFibre b C V hV t)
    (hy : y.val ∈ φ.source) : (φ y.val).1 = t.val := by
  rw [hp _ hy]
  exact congrArg Subtype.val y.property

/-- In a chart `φ` of a space over `C`, the outer coefficient `α_i(U_i) ∂_z U_i` does not depend on
the piece `i`. -/
theorem rf5_outer_chart_compat {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ, ℂ) ω C] {O : Set C} {P : rf2_PieceCover C O} {Y : Type}
    [TopologicalSpace Y] (φ : OpenPartialHomeomorph (Y × C) ((Fin 10 → ℂ) × ℂ))
    (α : rf2_bddForm P) {p : (Fin 10 → ℂ) × ℂ} (hpt : p ∈ φ.target) (i j : Fin P.n)
    (hi : (φ.symm p).2 ∈ (P.chart i).source) (hi' : P.chart i (φ.symm p).2 ∈ P.piece i)
    (hj : (φ.symm p).2 ∈ (P.chart j).source) (hj' : P.chart j (φ.symm p).2 ∈ P.piece j)
    (hd : DifferentiableAt ℂ ((fun q : Y × C ↦ P.chart i q.2) ∘ φ.symm) p) :
    rf4_extendBdd (α.val i) (((fun q : Y × C ↦ P.chart i q.2) ∘ φ.symm) p) *
        fderiv ℂ ((fun q : Y × C ↦ P.chart i q.2) ∘ φ.symm) p ((0 : Fin 10 → ℂ), (1 : ℂ)) =
      rf4_extendBdd (α.val j) (((fun q : Y × C ↦ P.chart j q.2) ∘ φ.symm) p) *
        fderiv ℂ ((fun q : Y × C ↦ P.chart j q.2) ∘ φ.symm) p ((0 : Fin 10 → ℂ), (1 : ℂ)) := by
  have hcomp := α.property i j ⟨_, hi'⟩ ⟨_, hj'⟩ (by
    simp only [(P.chart i).left_inv hi, (P.chart j).left_inv hj])
  have hT : DifferentiableAt ℂ (P.chart j ∘ (P.chart i).symm) (P.chart i (φ.symm p).2) :=
    (rf5_transition_analyticAt (P.analytic i) (P.analytic j) ((P.chart i).map_source hi)
      (by rw [(P.chart i).left_inv hi]; exact hj)).differentiableAt
  have hN : IsOpen (φ.target ∩ φ.symm ⁻¹' (Prod.snd ⁻¹' (P.chart i).source)) :=
    φ.isOpen_inter_preimage_symm ((P.chart i).open_source.preimage continuous_snd)
  have hev : ((fun q : Y × C ↦ P.chart j q.2) ∘ φ.symm) =ᶠ[𝓝 p]
      (P.chart j ∘ (P.chart i).symm) ∘ ((fun q : Y × C ↦ P.chart i q.2) ∘ φ.symm) := by
    filter_upwards [hN.mem_nhds ⟨hpt, hi⟩] with q hq
    simp [(P.chart i).left_inv hq.2]
  rw [hev.fderiv_eq, fderiv_comp p hT hd]
  simp only [rf4_extendBdd, Function.comp_apply, hi', hj', ↓reduceDIte]
  rw [hcomp]
  change _ = _ * (fderiv ℂ (P.chart j ∘ (P.chart i).symm) (P.chart i (φ.symm p).2)
    (fderiv ℂ ((fun q : Y × C ↦ P.chart i q.2) ∘ φ.symm) p ((0 : Fin 10 → ℂ), (1 : ℂ))))
  set w : ℂ := fderiv ℂ ((fun q : Y × C ↦ P.chart i q.2) ∘ φ.symm) p ((0 : Fin 10 → ℂ), (1 : ℂ))
  rw [show w = w • (1 : ℂ) by simp, ContinuousLinearMap.map_smul, fderiv_apply_one_eq_deriv,
    smul_eq_mul]
  simp only [smul_eq_mul, mul_one]
  ring

end HodgeLean.Foundations.Program
