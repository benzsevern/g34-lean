module

public import HodgeLean.Foundations.Program.RiemannRochProofs.Part01Part1

@[expose] public section
set_option maxHeartbeats 400000
noncomputable section
open Manifold Set Filter Topology
open TauCeti.Contour
open MeasureTheory
open scoped ContDiff
namespace HodgeLean.Foundations.Program
attribute [local instance] b4cov_sphChartedSpace b4cov_sph_isManifold
local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {E C : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace C] [ChartedSpace E C] [IsManifold 𝓘(ℂ, E) ω C]

section ResidueCutoffs

local instance : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
attribute [local instance] b3Forms_isManifold_real

/-- A real linear projection of a fibrewise complex linear form in B3's representation.
Source: Mathlib `ContinuousAlternatingMap.ofSubsingleton`.
Tag: RiemannRochRes. -/
def b4c_residue_realForm (hE : Module.finrank ℂ E = 1)
    (θ : TangentBundle 𝓘(ℂ, E) C → ℂ) (P : ℂ →L[ℝ] ℝ) :
    C → E [⋀^Fin 1]→L[ℝ] ℝ :=
  fun x ↦ ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
    (P.comp (((θ ⟨x, b4cov_lineEquiv hE 1⟩) •
      (b4cov_lineEquiv hE).symm.toContinuousLinearMap).restrictScalars ℝ))

/-- Evaluation of the projected form agrees with projection of its fibrewise value.
Tag: RiemannRochRes. -/
theorem b4c_residue_realForm_apply (hE : Module.finrank ℂ E = 1)
    (θ : TangentBundle 𝓘(ℂ, E) C → ℂ) (hθ : HurwitzPrymRR_IsLinear θ)
    (P : ℂ →L[ℝ] ℝ) (x : C) (v : E) :
    b4c_residue_realForm hE θ P x (fun _ ↦ v) = P (θ ⟨x, v⟩) := by
  change P (θ ⟨x, b4cov_lineEquiv hE 1⟩ * (b4cov_lineEquiv hE).symm v) = _
  rw [← b4c_residue_linear_value hE θ hθ x v]

/-- The local projected form evaluates on the corresponding chart vector.
Tag: RiemannRochRes. -/
theorem b4c_residue_loc_realForm_apply (hE : Module.finrank ℂ E = 1)
    (θ : TangentBundle 𝓘(ℂ, E) C → ℂ) (hθ : HurwitzPrymRR_IsLinear θ)
    (P : ℂ →L[ℝ] ℝ) {x : C} {u : E} (hu : u ∈ (chartAt E x).target) (v : E) :
    b3Forms_loc (b4c_residue_realForm hE θ P) x u (fun _ ↦ v) =
      P (θ (b3Forms_chartVec x v u)) := by
  simp only [b3Forms_loc, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rw [b3Forms_fderiv_tr_real (b3Forms_mem_trDom_self hu)]
  exact b4c_residue_realForm_apply hE θ hθ P _ _

/-- Smoothness at every chart centre suffices for a family of differential forms.
Tag: RiemannRochRes. -/
theorem b4c_residue_smooth_of_centres [FiniteDimensional ℂ E] {k : ℕ}
    (α : C → E [⋀^Fin k]→L[ℝ] ℝ)
    (hα : ∀ x, ContDiffAt ℝ ∞ (b3Forms_loc α x) (chartAt E x x)) :
    b3Forms_IsSmooth α := by
  intro x u hu
  let y := (chartAt E x).symm u
  have hxy : u ∈ b3Forms_trDom x y := b3Forms_mem_trDom_self hu
  have htr : ContDiffAt ℝ ∞ (b3Forms_tr x y) u :=
    (b3Forms_contDiffOn_tr x y).contDiffAt
      ((b3Forms_isOpen_trDom x y).mem_nhds hxy)
  have hval : b3Forms_tr x y u = chartAt E y y := rfl
  have hg := (hα y).comp u htr
  have hfd : ContDiffAt ℝ ∞ (fderiv ℝ (b3Forms_tr x y)) u :=
    ((b3Forms_contDiffOn_tr x y).fderiv_of_isOpen
      (b3Forms_isOpen_trDom x y) (m := ∞) (by simp)).contDiffAt
        ((b3Forms_isOpen_trDom x y).mem_nhds hxy)
  have hop : ContDiff ℝ ∞ (fun p : (E [⋀^Fin k]→L[ℝ] ℝ) × (E →L[ℝ] E) ↦
      p.1.compContinuousLinearMap p.2) :=
    contDiffOn_univ.mp (b3Forms_contDiffOn_comp contDiff_fst.contDiffOn
      contDiff_snd.contDiffOn)
  have hcAt := hop.contDiffAt.comp u (hg.prodMk hfd)
  apply (hcAt.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [(b3Forms_isOpen_trDom x y).mem_nhds hxy] with v hv
  exact b3Forms_loc_eq_comp α hv

/-- A smooth multiplier vanishing near the poles gives smooth centred coefficients for
the normalized global form.
Tag: RiemannRochRes. -/
theorem b4c_residue_cutoff_coefficient_smooth (hE : Module.finrank ℂ E = 1)
    (w : b4c_MeroForm E C hE) (μ : C → ℝ)
    (hμ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ μ)
    (hpoles : ∀ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 < 0 → μ =ᶠ[𝓝 x] 0)
    (x : C) :
    ContDiffAt ℝ ∞ (HurwitzPrymRR_loc hE
      (fun v ↦ (μ v.proj : ℂ) * b4c_residue_normalizedForm hE w v) x) 0 := by
  let L := b4cov_lineEquiv hE
  let e := chartAt E x
  let A : ℂ → E := fun τ ↦ e x + L τ
  have hA : ContDiffAt ℝ ∞ A 0 :=
    contDiffAt_const.add (L.contDiff.restrict_scalars ℝ).contDiffAt
  have hA0 : A 0 = e x := by simp [A]
  have htarget : e x ∈ e.target := e.map_source (mem_chart_source E x)
  have hchart : ContDiffAt ℝ ∞ (μ ∘ e.symm) (A 0) := by
    rw [hA0]
    exact ((b3Forms_isSmooth_fun_iff μ).mp (b3Forms_isSmooth_fun hμ) x).contDiffAt
      (e.open_target.mem_nhds htarget)
  have hμA : ContDiffAt ℝ ∞ (fun τ ↦ (μ (e.symm (A τ)) : ℂ)) 0 :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp 0 (hchart.comp 0 hA)
  change ContDiffAt ℝ ∞ (fun τ ↦ (μ (e.symm (A τ)) : ℂ) *
    HurwitzPrymRR_loc hE (b4c_residue_normalizedForm hE w) x τ) 0
  by_cases horder : 0 ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0
  · exact hμA.mul ((b4c_residue_normalizedForm_analytic hE w x horder).contDiffAt.restrict_scalars ℝ)
  · have hymap : Tendsto (fun τ ↦ e.symm (A τ)) (𝓝 0) (𝓝 x) := by
      have ht := (e.continuousAt_symm htarget).tendsto
      rw [e.left_inv (mem_chart_source E x)] at ht
      have hAt : Tendsto A (𝓝 0) (𝓝 (e x)) := hA0 ▸ hA.continuousAt.tendsto
      exact ht.comp hAt
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [hymap.eventually (hpoles x (lt_of_not_ge horder))] with τ hτ
    simp only [Pi.zero_apply] at hτ
    simp only [hτ, Complex.ofReal_zero, zero_mul]

/-- The inverse tangent trivialization agrees with the derivative of the chart transition.
Tag: RiemannRochRes. -/
theorem b4c_residue_vec_chart {x : C} {u : E}
    (hu : u ∈ (chartAt E x).target) (v : E) :
    b4cov_vec x ((chartAt E x).symm u) v =
      (b3Forms_chartVec x v u).2 := by
  have hy := (chartAt E x).map_target hu
  rw [b4cov_vec, ← Bundle.Trivialization.symmL_apply (R := ℂ) _
    (b4cov_mem_baseSet x _ (by simpa only [extChartAt_source] using hy)), TangentBundle.symmL_trivializationAt_eq_core hy]
  simp only [tangentBundleCore_coordChange_achart, extChartAt,
    OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id,
    fderivWithin_univ, Function.id_comp, Function.comp_id,
    (chartAt E x).right_inv hu]
  rfl

/-- The local real projection is the centred coefficient evaluated on the line coordinate.
Tag: RiemannRochRes. -/
theorem b4c_residue_loc_realForm_coefficient (hE : Module.finrank ℂ E = 1)
    (θ : TangentBundle 𝓘(ℂ, E) C → ℂ) (hθ : HurwitzPrymRR_IsLinear θ)
    (P : ℂ →L[ℝ] ℝ) {x : C} {u : E} (hu : u ∈ (chartAt E x).target) (v : E) :
    b3Forms_loc (b4c_residue_realForm hE θ P) x u (fun _ ↦ v) =
      P (HurwitzPrymRR_loc hE θ x
        ((b4cov_lineEquiv hE).symm (u - chartAt E x x)) *
          (b4cov_lineEquiv hE).symm v) := by
  rw [b4c_residue_loc_realForm_apply hE θ hθ P hu]
  have hv : v = (b4cov_lineEquiv hE).symm v • b4cov_lineEquiv hE 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
    exact ((b4cov_lineEquiv hE).apply_symm_apply v).symm
  have hy : (chartAt E x).symm u ∈ (extChartAt 𝓘(ℂ, E) x).source :=
    by simpa only [extChartAt_source] using (chartAt E x).map_target hu
  have hvec : b3Forms_chartVec x v u =
      ⟨(chartAt E x).symm u, b4cov_vec x ((chartAt E x).symm u) v⟩ :=
    congrArg (fun t : TangentSpace 𝓘(ℂ, E) ((chartAt E x).symm u) ↦
      (⟨(chartAt E x).symm u, t⟩ : TangentBundle 𝓘(ℂ, E) C))
        (b4c_residue_vec_chart hu v).symm
  rw [hvec]
  have hscaled : θ ⟨(chartAt E x).symm u, b4cov_vec x ((chartAt E x).symm u) v⟩ =
      (b4cov_lineEquiv hE).symm v * θ ⟨(chartAt E x).symm u,
        b4cov_vec x ((chartAt E x).symm u) (b4cov_lineEquiv hE 1)⟩ := by
    calc
      _ = θ ⟨(chartAt E x).symm u, b4cov_vec x ((chartAt E x).symm u)
          ((b4cov_lineEquiv hE).symm v • b4cov_lineEquiv hE 1)⟩ :=
        congrArg (fun t ↦ θ ⟨(chartAt E x).symm u,
          b4cov_vec x ((chartAt E x).symm u) t⟩) hv
      _ = _ := by
        rw [b4cov_vec_smul x _ hy]
        exact hθ.smul _ _ _
  rw [hscaled]
  apply congrArg P
  have hcoord : extChartAt 𝓘(ℂ, E) x x +
      b4cov_lineEquiv hE ((b4cov_lineEquiv hE).symm (u - chartAt E x x)) = u := by
    rw [ContinuousLinearEquiv.apply_symm_apply]
    change chartAt E x x + (u - chartAt E x x) = u
    abel
  change _ = b4cov_coef θ x (b4cov_lineEquiv hE 1)
    (extChartAt 𝓘(ℂ, E) x x +
      b4cov_lineEquiv hE ((b4cov_lineEquiv hE).symm (u - chartAt E x x))) * _
  rw [hcoord]
  exact mul_comm _ _



/-- Smooth centred coefficients give smooth real projections of a complex linear form.
Tag: RiemannRochRes. -/
theorem b4c_residue_realForm_smooth (hE : Module.finrank ℂ E = 1)
    (θ : TangentBundle 𝓘(ℂ, E) C → ℂ) (hθ : HurwitzPrymRR_IsLinear θ)
    (P : ℂ →L[ℝ] ℝ)
    (hs : ∀ x, ContDiffAt ℝ ∞ (HurwitzPrymRR_loc hE θ x) 0) :
    b3Forms_IsSmooth (b4c_residue_realForm hE θ P) := by
  have : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ hE
  let L := b4cov_lineEquiv hE
  let A : ℂ → E [⋀^Fin 1]→L[ℝ] ℝ := fun c ↦
    ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
      (P.comp ((c • L.symm.toContinuousLinearMap).restrictScalars ℝ))
  have hA : ContDiff ℝ ∞ A := by
    apply contDiffOn_univ.mp
    apply b3Forms_contDiffOn_of_apply
    intro v
    change ContDiffOn ℝ ∞ (fun c ↦ P (c * L.symm v)) univ
    exact P.contDiff.comp_contDiffOn (contDiffOn_id.mul contDiffOn_const)
  apply b4c_residue_smooth_of_centres
  intro x
  have harg : ContDiffAt ℝ ∞ (fun u : E ↦ L.symm (u - chartAt E x x))
      (chartAt E x x) :=
    (L.symm.contDiff.restrict_scalars ℝ).contDiffAt.comp _
      (contDiffAt_id.sub contDiffAt_const)
  have harg0 : L.symm (chartAt E x x - chartAt E x x) = 0 := by simp
  have hs' : ContDiffAt ℝ ∞ (HurwitzPrymRR_loc hE θ x)
      (L.symm (chartAt E x x - chartAt E x x)) := harg0 ▸ hs x
  have hg := hs'.comp (chartAt E x x) harg
  have h := hA.contDiffAt.comp (chartAt E x x) hg
  apply h.congr_of_eventuallyEq
  filter_upwards [(chartAt E x).open_target.mem_nhds
    ((chartAt E x).map_source (mem_chart_source E x))] with u hu
  ext v
  have hv : v = fun _ ↦ v 0 := funext fun i ↦ by fin_cases i; rfl
  rw [hv]
  exact b4c_residue_loc_realForm_coefficient hE θ hθ P hu (v 0)


/-- A multiplier vanishing near the poles gives a smooth global projected form.
Tag: RiemannRochRes. -/
theorem b4c_residue_smooth_global (hE : Module.finrank ℂ E = 1)
    (w : b4c_MeroForm E C hE) (μ : C → ℝ)
    (hμ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ μ)
    (hpoles : ∀ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 < 0 → μ =ᶠ[𝓝 x] 0)
    (P : ℂ →L[ℝ] ℝ) :
    b3Forms_IsSmooth (b4c_residue_realForm hE
      (fun v ↦ (μ v.proj : ℂ) * b4c_residue_normalizedForm hE w v) P) := by
  apply b4c_residue_realForm_smooth hE
  · intro x a v v'
    change (μ x : ℂ) * b4c_residue_normalizedForm hE w ⟨x, a • v + v'⟩ = _
    rw [b4c_residue_normalizedForm_linear hE w x a v v']
    change (μ x : ℂ) * (a * _ + _) = a * ((μ x : ℂ) * _) + (μ x : ℂ) * _
    ring
  · exact b4c_residue_cutoff_coefficient_smooth hE w μ hμ hpoles


/-- In the oriented line frame, B3's exterior derivative is the complex derivative density.
Tag: RiemannRochRes. -/
theorem b4c_residue_realForm_derivative (hE : Module.finrank ℂ E = 1)
    (θ : TangentBundle 𝓘(ℂ, E) C → ℂ) (hθ : HurwitzPrymRR_IsLinear θ)
    (P : ℂ →L[ℝ] ℝ)
    (hs : ∀ x, ContDiffAt ℝ ∞ (HurwitzPrymRR_loc hE θ x) 0) (x : C) :
    b3Forms_d (b4c_residue_realForm hE θ P) x
      ![b4cov_lineEquiv hE 1, b4cov_lineEquiv hE Complex.I] =
      P (Complex.I * fderiv ℝ (HurwitzPrymRR_loc hE θ x) 0 1 -
        fderiv ℝ (HurwitzPrymRR_loc hE θ x) 0 Complex.I) := by
  have : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ hE
  let L := b4cov_lineEquiv hE
  let α := b4c_residue_realForm hE θ P
  let g := HurwitzPrymRR_loc hE θ x
  let u := chartAt E x x
  have hu : u ∈ (chartAt E x).target := (chartAt E x).map_source (mem_chart_source E x)
  have hdiff : DifferentiableAt ℝ g 0 := (hs x).differentiableAt (by simp)
  have hT : HasFDerivAt (fun t : E ↦ L.symm (t - u))
      (L.symm.toContinuousLinearMap.restrictScalars ℝ) u := by
    convert (L.symm.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp u
      ((hasFDerivAt_id u).sub_const u) using 1 <;> ext t <;> simp
  have hTu : L.symm (u - u) = 0 := by simp
  have hdg : HasFDerivAt (fun t : E ↦ g (L.symm (t - u)))
      ((fderiv ℝ g 0).comp (L.symm.toContinuousLinearMap.restrictScalars ℝ)) u := by
    have hzero : HasFDerivAt g (fderiv ℝ g 0) (L.symm (u - u)) :=
      hTu ▸ hdiff.hasFDerivAt
    exact hzero.comp u hT
  have hd : ∀ v t : E,
      fderiv ℝ (fun q ↦ b3Forms_loc α x q (fun _ ↦ v)) u t =
        P (fderiv ℝ g 0 (L.symm t) * L.symm v) := by
    intro v t
    have heq : (fun q ↦ b3Forms_loc α x q (fun _ ↦ v)) =ᶠ[𝓝 u]
        (fun q ↦ P (g (L.symm (q - u)) * L.symm v)) := by
      filter_upwards [(chartAt E x).open_target.mem_nhds hu] with q hq
      exact b4c_residue_loc_realForm_coefficient hE θ hθ P hq v
    rw [heq.fderiv_eq]
    have hh := P.hasFDerivAt.comp u (hdg.mul_const (L.symm v))
    change (fderiv ℝ (P ∘ fun q ↦ g (L.symm (q - u)) * L.symm v) u) t = _
    rw [hh.fderiv]
    change P (L.symm v * fderiv ℝ g 0 (L.symm t)) = _
    rw [mul_comm]
  change extDeriv (b3Forms_loc α x) u _ = _
  rw [extDeriv_apply ((b4c_residue_realForm_smooth hE θ hθ P hs).contDiffAt hu
      |>.differentiableAt (by simp)), Fin.sum_univ_two]
  have e0 : Fin.removeNth 0 ![L 1, L Complex.I] = fun _ : Fin 1 ↦ L Complex.I := by
    ext i; fin_cases i; rfl
  have e1 : Fin.removeNth 1 ![L 1, L Complex.I] = fun _ : Fin 1 ↦ L 1 := by
    ext i; fin_cases i; rfl
  change _ + _ = _
  rw [e0, e1, hd, hd]
  simp [L, g, mul_comm, sub_eq_add_neg]


/-- Compactness and isolated meromorphic singularities give finitely many poles.
Tag: RiemannRochRes. -/
theorem b4c_residue_poles_finite [CompactSpace C]
    (hE : Module.finrank ℂ E = 1) (w : b4c_MeroForm E C hE) :
    {x : C | meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 < 0}.Finite := by
  classical
  let U : C → Set C := fun x ↦ {y | meromorphicOrderAt
    (HurwitzPrymRR_loc hE w y) 0 < 0 → y = x}
  have hU : ∀ x, U x ∈ 𝓝 x := by
    intro x
    let e := extChartAt 𝓘(ℂ, E) x
    let L := b4cov_lineEquiv hE
    have hx : x ∈ e.source := mem_extChartAt_source x
    have hA : ∀ᶠ τ in 𝓝 (0 : ℂ), τ ≠ 0 →
        AnalyticAt ℂ (HurwitzPrymRR_loc hE w x) τ := by
      simpa only [eventually_nhdsWithin_iff, mem_compl_singleton_iff] using
        (w.2.2 x).eventually_analyticAt
    have hT : Tendsto (fun y ↦ L.symm (e y - e x)) (𝓝 x) (𝓝 0) := by
      have h : ContinuousAt (fun y ↦ L.symm (e y - e x)) x :=
        L.symm.continuous.continuousAt.comp
        ((continuousAt_extChartAt (I := 𝓘(ℂ, E)) x).sub continuousAt_const)
      simpa only [sub_self, map_zero] using h.tendsto
    filter_upwards [(isOpen_extChartAt_source x).mem_nhds hx, hT.eventually hA] with y hy hAy
    intro hp
    by_contra hne
    have hcoord : L.symm (e y - e x) ≠ 0 := by
      intro hz
      have heq : e y = e x := sub_eq_zero.mp (L.symm.injective (hz.trans L.symm.map_zero.symm))
      exact hne (e.injOn hy hx heq)
    have han := b4c_residue_analytic_chart hE w w.2.1 x y hy (hAy hcoord)
    exact not_lt_of_ge han.meromorphicOrderAt_nonneg hp
  obtain ⟨t, ht⟩ := finite_cover_nhds hU
  apply t.finite_toSet.subset
  intro y hy
  have hym : y ∈ ⋃ x ∈ t, U x := by rw [ht]; trivial
  obtain ⟨x, hx, hxy⟩ := Set.mem_iUnion₂.mp hym
  exact (hxy hy) ▸ hx

/-- The residue sum is supported on the finite pole set.
Tag: RiemannRochRes. -/
theorem b4c_residue_finsum_eq_poles_sum [CompactSpace C]
    (hE : Module.finrank ℂ E = 1) (w : b4c_MeroForm E C hE) :
    ∑ᶠ x : C, b4c_res (hE := hE) w x =
      ∑ x ∈ (b4c_residue_poles_finite hE w).toFinset, b4c_res (hE := hE) w x := by
  classical
  apply finsum_eq_sum_of_support_subset
  intro x hx
  apply (b4c_residue_poles_finite hE w).mem_toFinset.mpr
  by_contra h
  exact hx (TauCeti.Contour.residue_eq_zero_of_meromorphicOrderAt_nonneg (le_of_not_gt h))

/-- The real basis transported from `(1, i)` through the fixed complex line coordinate.
Source: Mathlib `Complex.basisOneI` and `Module.Basis.map`.
Tag: RiemannRochRes. -/
def b4c_residue_basis (hE : Module.finrank ℂ E = 1) : Module.Basis (Fin 2) ℝ E :=
  Complex.basisOneI.map ((b4cov_lineEquiv hE).toLinearEquiv.restrictScalars ℝ)

/-- The transported real basis has the vectors used by the coefficient derivative formula.
Tag: RiemannRochRes. -/
theorem b4c_residue_basis_coe (hE : Module.finrank ℂ E = 1) :
    (b4c_residue_basis hE : Fin 2 → E) =
      ![b4cov_lineEquiv hE 1, b4cov_lineEquiv hE Complex.I] := by
  ext i
  fin_cases i <;> simp [b4c_residue_basis]

/-- The basis Haar integral is the complex Lebesgue integral in translated line coordinates.
Tag: RiemannRochRes. -/
theorem b4c_residue_integral_coordinates [MeasurableSpace E] [BorelSpace E]
    (hE : Module.finrank ℂ E = 1) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (c : E) :
    ∫ u, f u ∂(b4c_residue_basis hE).addHaar =
      ∫ z : ℂ, f (c + b4cov_lineEquiv hE z) := by
  have : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ hE
  let R : ℂ ≃L[ℝ] E :=
    { toLinearEquiv := (b4cov_lineEquiv hE).toLinearEquiv.restrictScalars ℝ
      continuous_toFun := (b4cov_lineEquiv hE).continuous
      continuous_invFun := (b4cov_lineEquiv hE).symm.continuous }
  have hvol : Complex.basisOneI.addHaar = (volume : Measure ℂ) := by
    rw [Module.Basis.addHaar_eq_iff]
    simpa using Complex.orthonormalBasisOneI.volume_parallelepiped
  have hmap : (b4c_residue_basis hE).addHaar = Measure.map R volume := by
    rw [← hvol, Module.Basis.map_addHaar]
    rfl
  have hme : MeasurableEmbedding R := R.toHomeomorph.measurableEmbedding
  rw [← integral_add_left_eq_self (μ := (b4c_residue_basis hE).addHaar) _ c, hmap,
    hme.integral_map]
  rfl

/-- Chart integrals use complex Lebesgue measure in the centred line coordinate.
Tag: RiemannRochRes. -/
theorem b4c_residue_chartIntegral_coordinates [MeasurableSpace E] [BorelSpace E]
    (hE : Module.finrank ℂ E = 1) (α : C → E [⋀^Fin 2]→L[ℝ] ℝ) (x : C) :
    b3Forms_chartIntegral (b4c_residue_basis hE) x α =
      ∫ z : ℂ, b3Forms_chartFun (b4c_residue_basis hE) x α
        (chartAt E x x + b4cov_lineEquiv hE z) := by
  exact b4c_residue_integral_coordinates hE _ _
/-- The exterior derivative in an arbitrary chart has the centred complex derivative density.
Tag: RiemannRochRes. -/
theorem b4c_residue_loc_derivative (hE : Module.finrank ℂ E = 1)
    (θ : TangentBundle 𝓘(ℂ, E) C → ℂ) (hθ : HurwitzPrymRR_IsLinear θ)
    (P : ℂ →L[ℝ] ℝ)
    (hs : ∀ x, ContDiffAt ℝ ∞ (HurwitzPrymRR_loc hE θ x) 0)
    (x : C) (z : ℂ)
    (hz : chartAt E x x + b4cov_lineEquiv hE z ∈ (chartAt E x).target)
    (hg : DifferentiableAt ℝ (HurwitzPrymRR_loc hE θ x) z) :
    b3Forms_loc (b3Forms_d (b4c_residue_realForm hE θ P)) x
      (chartAt E x x + b4cov_lineEquiv hE z)
      ![b4cov_lineEquiv hE 1, b4cov_lineEquiv hE Complex.I] =
      P (Complex.I * fderiv ℝ (HurwitzPrymRR_loc hE θ x) z 1 -
        fderiv ℝ (HurwitzPrymRR_loc hE θ x) z Complex.I) := by
  have : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ hE
  let L := b4cov_lineEquiv hE
  let α := b4c_residue_realForm hE θ P
  let g := HurwitzPrymRR_loc hE θ x
  let c := chartAt E x x
  let u := c + L z
  have hu : u ∈ (chartAt E x).target := hz
  have hdiff : DifferentiableAt ℝ g z := hg
  have hT : HasFDerivAt (fun t : E ↦ L.symm (t - c))
      (L.symm.toContinuousLinearMap.restrictScalars ℝ) u := by
    convert (L.symm.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp u
      ((hasFDerivAt_id u).sub_const c) using 1 <;> ext t <;> simp
  have hTu : L.symm (u - c) = z := by simp [u]
  have hdg : HasFDerivAt (fun t : E ↦ g (L.symm (t - c)))
      ((fderiv ℝ g z).comp (L.symm.toContinuousLinearMap.restrictScalars ℝ)) u := by
    have hzero : HasFDerivAt g (fderiv ℝ g z) (L.symm (u - c)) :=
      hTu ▸ hdiff.hasFDerivAt
    exact hzero.comp u hT
  have hd : ∀ v t : E,
      fderiv ℝ (fun q ↦ b3Forms_loc α x q (fun _ ↦ v)) u t =
        P (fderiv ℝ g z (L.symm t) * L.symm v) := by
    intro v t
    have heq : (fun q ↦ b3Forms_loc α x q (fun _ ↦ v)) =ᶠ[𝓝 u]
        (fun q ↦ P (g (L.symm (q - c)) * L.symm v)) := by
      filter_upwards [(chartAt E x).open_target.mem_nhds hu] with q hq
      exact b4c_residue_loc_realForm_coefficient hE θ hθ P hq v
    rw [heq.fderiv_eq]
    have hh := P.hasFDerivAt.comp u (hdg.mul_const (L.symm v))
    change (fderiv ℝ (P ∘ fun q ↦ g (L.symm (q - c)) * L.symm v) u) t = _
    rw [hh.fderiv]
    change P (L.symm v * fderiv ℝ g z (L.symm t)) = _
    rw [mul_comm]
  rw [b3Forms_loc_d (b4c_residue_realForm_smooth hE θ hθ P hs) x hz]
  change extDeriv (b3Forms_loc α x) u _ = _
  rw [extDeriv_apply ((b4c_residue_realForm_smooth hE θ hθ P hs).contDiffAt hu
      |>.differentiableAt (by simp)), Fin.sum_univ_two]
  have e0 : Fin.removeNth 0 ![L 1, L Complex.I] = fun _ : Fin 1 ↦ L Complex.I := by
    ext i; fin_cases i; rfl
  have e1 : Fin.removeNth 1 ![L 1, L Complex.I] = fun _ : Fin 1 ↦ L 1 := by
    ext i; fin_cases i; rfl
  change _ + _ = _
  rw [e0, e1, hd, hd]
  simp [L, g, mul_comm, sub_eq_add_neg]


/-- Smooth scalar zero-forms are smooth manifold functions.
Tag: RiemannRochRes. -/
theorem b4c_residue_contMDiff_of_smooth_fun (f : C → ℝ)
    (hf : b3Forms_IsSmooth (b3Forms_fun (E := E) f)) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f := by
  intro x
  let e := chartAt E x
  have hx : x ∈ e.source := mem_chart_source E x
  have hg : ContDiffAt ℝ ∞ (f ∘ e.symm) (e x) :=
    ((b3Forms_isSmooth_fun_iff f).mp hf x).contDiffAt (e.open_target.mem_nhds (e.map_source hx))
  have he : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e x :=
    (contMDiffOn_chart (I := 𝓘(ℝ, E)) (x := x)).contMDiffAt (e.open_source.mem_nhds hx)
  have h := hg.contMDiffAt.comp x he
  apply h.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  simp only [Function.comp_apply, e.left_inv hy]

/-- A function in the fixed centred complex coordinate, extended by zero outside the chart.
Source: Mathlib `chartAt`; B3 chart functions `b3Rest_cfun`.
Tag: RiemannRochRes. -/
def b4c_residue_chartFunction (hE : Module.finrank ℂ E = 1) (x : C) (g : ℂ → ℝ) : C → ℝ :=
  fun y ↦ if y ∈ (chartAt E x).source then
    g ((b4cov_lineEquiv hE).symm (chartAt E x y - chartAt E x x)) else 0

/-- Compactly supported smooth coordinate functions extend smoothly to the manifold.
Tag: RiemannRochRes. -/
theorem b4c_residue_chartFunction_smooth [T2Space C]
    (hE : Module.finrank ℂ E = 1) (x : C) (g : ℂ → ℝ)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hgs : ∀ z ∈ tsupport g, chartAt E x x + b4cov_lineEquiv hE z ∈ (chartAt E x).target) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (b4c_residue_chartFunction hE x g) := by
  classical
  have : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ hE
  let L := b4cov_lineEquiv hE
  let R : ℂ ≃L[ℝ] E :=
    { toLinearEquiv := L.toLinearEquiv.restrictScalars ℝ
      continuous_toFun := L.continuous
      continuous_invFun := L.symm.continuous }
  let T : ℂ ≃L[ℝ] ℂ := (b3Rest_L hE).trans R.symm
  have hgc' : HasCompactSupport (g ∘ T) := hgc.comp_homeomorph T.toHomeomorph
  have hgs' : ∀ z ∈ tsupport (g ∘ T), b3Rest_ζ hE x z ∈ (chartAt E x).target := by
    intro z hz
    have hz' : T z ∈ tsupport g := tsupport_comp_subset_preimage g T.continuous hz
    have heq : b3Rest_ζ hE x z = chartAt E x x + L (T z) := by
      change chartAt E x x + b3Rest_L hE z =
        chartAt E x x + L (L.symm (b3Rest_L hE z))
      rw [ContinuousLinearEquiv.apply_symm_apply]
    rw [heq]
    exact hgs (T z) hz'
  have hs := b3Rest_smoothFun_cfun hE x (hg.comp T.contDiff) hgc' hgs'
  have heq : b4c_residue_chartFunction hE x g = b3Rest_cfun hE x (g ∘ T) := by
    funext y
    unfold b4c_residue_chartFunction b3Rest_cfun
    split_ifs
    · change g (L.symm _) = g (L.symm (b3Rest_L hE ((b3Rest_L hE).symm _)))
      rw [ContinuousLinearEquiv.apply_symm_apply]
    · rfl
  rw [heq]
  exact b4c_residue_contMDiff_of_smooth_fun _ hs

/-- The extended chart function recovers its prescribed complex-coordinate values.
Tag: RiemannRochRes. -/
theorem b4c_residue_chartFunction_coordinates (hE : Module.finrank ℂ E = 1)
    (x : C) (g : ℂ → ℝ) {z : ℂ}
    (hz : chartAt E x x + b4cov_lineEquiv hE z ∈ (chartAt E x).target) :
    b4c_residue_chartFunction hE x g
      ((chartAt E x).symm (chartAt E x x + b4cov_lineEquiv hE z)) = g z := by
  simp only [b4c_residue_chartFunction, (chartAt E x).map_target hz, ite_true,
    (chartAt E x).right_inv hz, add_sub_cancel_left, ContinuousLinearEquiv.symm_apply_apply]

/-- The extended function has compact support inside its chart, over its planar support.
Tag: RiemannRochRes. -/
theorem b4c_residue_chartFunction_support [T2Space C]
    (hE : Module.finrank ℂ E = 1) (x : C) (g : ℂ → ℝ)
    (hgc : HasCompactSupport g)
    (hgs : ∀ z ∈ tsupport g, chartAt E x x + b4cov_lineEquiv hE z ∈ (chartAt E x).target) :
    HasCompactSupport (b4c_residue_chartFunction hE x g) ∧
      tsupport (b4c_residue_chartFunction hE x g) ⊆ (chartAt E x).source ∧
      tsupport (b4c_residue_chartFunction hE x g) ⊆
        (chartAt E x).symm '' ((fun z ↦ chartAt E x x + b4cov_lineEquiv hE z) '' tsupport g) := by
  classical
  let e := chartAt E x
  let L := b4cov_lineEquiv hE
  let A : ℂ → E := fun z ↦ e x + L z
  have hc : IsCompact (e.symm '' (A '' tsupport g)) :=
    (hgc.isCompact.image (continuous_const.add L.continuous)).image_of_continuousOn
      (e.continuousOn_symm.mono fun u ⟨z, hz, hzu⟩ ↦ hzu ▸ hgs z hz)
  have hs : tsupport (b4c_residue_chartFunction hE x g) ⊆ e.symm '' (A '' tsupport g) := by
    apply closure_minimal _ hc.isClosed
    intro p hp
    have hps : p ∈ e.source := by
      by_contra h
      exact hp (by simp [b4c_residue_chartFunction, show p ∉ (chartAt E x).source from h])
    let z := L.symm (e p - e x)
    have hgz : g z ≠ 0 := by
      intro h0
      exact hp (by simp only [b4c_residue_chartFunction, show p ∈ (chartAt E x).source from hps, ite_true]; exact h0)
    have hAz : A z = e p := by
      dsimp [A, z]
      rw [ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
    refine ⟨A z, ⟨z, subset_tsupport g hgz, rfl⟩, ?_⟩
    rw [hAz, e.left_inv hps]
  refine ⟨hc.of_isClosed_subset (isClosed_tsupport _) hs, ?_, hs⟩
  intro p hp
  obtain ⟨u, ⟨z, hz, rfl⟩, rfl⟩ := hs hp
  exact e.map_target (hgs z hz)

/-- A coordinate function equal to one near zero extends to one near the chart centre.
Tag: RiemannRochRes. -/
theorem b4c_residue_chartFunction_one (hE : Module.finrank ℂ E = 1)
    (x : C) (g : ℂ → ℝ) (hg : g =ᶠ[𝓝 0] fun _ ↦ (1 : ℝ)) :
    b4c_residue_chartFunction hE x g =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
  let e := chartAt E x
  let L := b4cov_lineEquiv hE
  have hx : x ∈ e.source := mem_chart_source E x
  have hT : Tendsto (fun y ↦ L.symm (e y - e x)) (𝓝 x) (𝓝 0) := by
    have h : ContinuousAt (fun y ↦ L.symm (e y - e x)) x :=
      L.symm.continuous.continuousAt.comp ((e.continuousAt hx).sub continuousAt_const)
    simpa only [sub_self, map_zero] using h.tendsto
  filter_upwards [e.open_source.mem_nhds hx, hT.eventually hg] with y hy hgy
  simp only [b4c_residue_chartFunction, show y ∈ (chartAt E x).source from hy, ite_true]
  exact hgy

/-- Smooth cutoffs around a finite set, with disjoint chart supports.
Tag: RiemannRochRes. -/
theorem b4c_residue_cutoff [T2Space C] [FiniteDimensional ℂ E]
    (s : Set C) (hs : s.Finite) :
    ∃ χ : C → C → ℝ,
      (∀ x, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (χ x)) ∧
      (∀ x, χ x =ᶠ[𝓝 x] 1) ∧
      (∀ x y, 0 ≤ χ x y ∧ χ x y ≤ 1) ∧
      (∀ x, HasCompactSupport (χ x)) ∧
      (∀ x, tsupport (χ x) ⊆ (chartAt E x).source) ∧
      s.PairwiseDisjoint (fun x ↦ tsupport (χ x)) := by
  obtain ⟨U, hU, hd⟩ := hs.t2_separation
  have hχ : ∀ x : C, ∃ f : SmoothBumpFunction 𝓘(ℝ, E) x,
      tsupport f ⊆ U x := by
    intro x
    obtain ⟨f, _, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport
      (I := 𝓘(ℝ, E)) x).mem_iff.mp ((hU x).2.mem_nhds (hU x).1)
    exact ⟨f, hf⟩
  choose χ hχ using hχ
  refine ⟨fun x ↦ χ x, fun x ↦ (χ x).contMDiff,
    fun x ↦ (χ x).eventuallyEq_one, fun x y ↦ ⟨(χ x).nonneg, (χ x).le_one⟩,
    fun x ↦ (χ x).hasCompactSupport,
    fun x ↦ (χ x).tsupport_subset_chartAt_source, ?_⟩
  intro x hx y hy hxy
  exact (hd hx hy hxy).mono (hχ x) (hχ y)

/-- The complementary finite cutoff multiplier vanishes near each selected point.
Tag: RiemannRochRes. -/
theorem b4c_residue_cutoff_vanishes {X : Type*} [TopologicalSpace X]
    (s : Finset X) (χ : X → X → ℝ)
    (hχ : ∀ x ∈ s, χ x =ᶠ[𝓝 x] 1)
    (hd : (s : Set X).PairwiseDisjoint (fun x ↦ tsupport (χ x)))
    {p : X} (hp : p ∈ s) :
    (fun y ↦ 1 - ∑ x ∈ s, χ x y) =ᶠ[𝓝 p] 0 := by
  filter_upwards [hχ p hp] with y hy
  have hpy : y ∈ tsupport (χ p) :=
    subset_tsupport _ (by simpa only [Function.mem_support, hy, Pi.one_apply] using
      (one_ne_zero : (1 : ℝ) ≠ 0))
  have hsum : ∑ x ∈ s, χ x y = χ p y := by
    apply Finset.sum_eq_single p
    · intro x hx hxp
      by_contra hne
      exact Set.disjoint_left.mp (hd hx hp hxp) (subset_tsupport _ hne) hpy
    · exact fun hnot ↦ (hnot hp).elim
  simp only [hsum, hy, Pi.one_apply, sub_self, Pi.zero_apply]

/-- Disjoint cutoffs for all poles give a smooth global form for every real projection.
Tag: RiemannRochRes. -/
theorem b4c_residue_cutoff_poles [T2Space C] [CompactSpace C]
    (hE : Module.finrank ℂ E = 1) (w : b4c_MeroForm E C hE) :
    let s := (b4c_residue_poles_finite hE w).toFinset
    ∃ χ : C → C → ℝ,
      (∀ x, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (χ x)) ∧
      (∀ x, χ x =ᶠ[𝓝 x] 1) ∧
      (∀ x y, 0 ≤ χ x y ∧ χ x y ≤ 1) ∧
      (∀ x, HasCompactSupport (χ x)) ∧
      (∀ x, tsupport (χ x) ⊆ (chartAt E x).source) ∧
      (s : Set C).PairwiseDisjoint (fun x ↦ tsupport (χ x)) ∧
      (∀ P : ℂ →L[ℝ] ℝ, b3Forms_IsSmooth (b4c_residue_realForm hE
        (fun v ↦ ((1 - ∑ x ∈ s, χ x v.proj : ℝ) : ℂ) *
          b4c_residue_normalizedForm hE w v) P)) := by
  classical
  have : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ hE
  let s := (b4c_residue_poles_finite hE w).toFinset
  obtain ⟨χ, hχ, hχone, hχbounds, hχcompact, hχchart, hχdisj⟩ :=
    b4c_residue_cutoff (E := E) (s : Set C) s.finite_toSet
  refine ⟨χ, hχ, hχone, hχbounds, hχcompact, hχchart, hχdisj, ?_⟩
  intro P
  apply b4c_residue_smooth_global hE w (fun y ↦ 1 - ∑ x ∈ s, χ x y)
  · exact contMDiff_const.sub (ContMDiff.sum fun i _ ↦ hχ i)
  · intro x hx
    apply b4c_residue_cutoff_vanishes s χ (fun i _ ↦ hχone i) hχdisj
    exact (b4c_residue_poles_finite hE w).mem_toFinset.mpr hx
/-- Boundaryless Stokes turns a finite decomposition of an exterior derivative into an
identity between integrals.
Tag: RiemannRochRes. -/
theorem b4c_residue_stokes [T2Space C] [CompactSpace C]
    [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
    (b : Module.Basis (Fin 2) ℝ E) {ι : Type*} (s : Finset ι)
    (η : C → E [⋀^Fin 1]→L[ℝ] ℝ)
    (ρ : ι → C → E [⋀^Fin 2]→L[ℝ] ℝ)
    (hη : b3Forms_IsSmooth η) (hρ : ∀ i ∈ s, b3Forms_IsSmooth (ρ i))
    (hd : b3Forms_d η = -(∑ i ∈ s, ρ i)) :
    ∑ i ∈ s, b3Forms_integral b (ρ i) = 0 := by
  have h := b3Forms_integral_d_eq_zero b3Forms_oriented_complex b hη
  rw [hd, ← neg_one_smul ℝ (∑ i ∈ s, ρ i), b3Forms_integral_smul,
    b3Forms_integral_finsetSum b s hρ] at h
  linarith

end ResidueCutoffs

/-- A planar meromorphic coefficient has an analytic representative away from its poles,
with the same punctured germs and residues.
Tag: RiemannRochRes. -/
theorem b4c_residue_local_normalization {g : ℂ → ℂ} {U : Set ℂ}
    (hg : MeromorphicOn g U) :
    ∃ G : ℂ → ℂ, MeromorphicOn G U ∧
      (∀ z ∈ U, G =ᶠ[𝓝[≠] z] g) ∧
      (∀ z ∈ U, 0 ≤ meromorphicOrderAt g z → AnalyticAt ℂ G z) ∧
      (∀ z ∈ U, residue G z = residue g z) := by
  refine ⟨toMeromorphicNFOn g U, (meromorphicNFOn_toMeromorphicNFOn g U).meromorphicOn,
    fun z hz ↦ hg.toMeromorphicNFOn_eq_self_on_nhdsNE hz, ?_, ?_⟩
  · intro z hz horder
    apply ((meromorphicNFOn_toMeromorphicNFOn g U) hz).meromorphicOrderAt_nonneg_iff_analyticAt.mp
    rwa [meromorphicOrderAt_toMeromorphicNFOn hg hz]
  · intro z hz
    exact residue_congr_nhdsNE (hg.toMeromorphicNFOn_eq_self_on_nhdsNE hz)

/-- Normalized coefficients respect an analytic coordinate change and its nonvanishing
multiplier on an entire neighbourhood, including the centre.
Tag: RiemannRochRes. -/
theorem b4c_residue_normalization_change {f g a ψ : ℂ → ℂ} {z : ℂ}
    (hf : MeromorphicAt f z) (hg : MeromorphicAt g (ψ z))
    (hψ : AnalyticAt ℂ ψ z) (hψ' : deriv ψ z ≠ 0)
    (ha : AnalyticAt ℂ a z) (ha0 : a z ≠ 0)
    (hfg : f =ᶠ[𝓝[≠] z] fun y ↦ a y * g (ψ y)) :
    toMeromorphicNFAt f z =ᶠ[𝓝 z]
      fun y ↦ a y * toMeromorphicNFAt g (ψ z) (ψ y) := by
  have hnf : MeromorphicNFAt
      (fun y ↦ a y * toMeromorphicNFAt g (ψ z) (ψ y)) z :=
    (meromorphicNFAt_toMeromorphicNFAt.comp_analyticAt hψ).smul_analytic ha ha0
  apply (meromorphicNFAt_toMeromorphicNFAt.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds hnf).mp
  apply hf.eq_nhdsNE_toMeromorphicNFAt.symm.trans
  apply hfg.trans
  have hcomp := hg.eq_nhdsNE_toMeromorphicNFAt.comp_tendsto
    (hψ.differentiableAt.hasDerivAt.tendsto_nhdsNE hψ')
  filter_upwards [hcomp] with y hy
  exact congrArg (a y * ·) hy

/-- Removing the poles of a normalized coefficient by a smooth cutoff produces a smooth
coefficient on the given planar domain.
Tag: RiemannRochRes. -/
theorem b4c_residue_smooth_local {g χ : ℂ → ℂ} {U : Set ℂ}
    (hg : MeromorphicOn g U) (hχ : ContDiff ℝ ∞ χ)
    (hpoles : ∀ z ∈ U, meromorphicOrderAt g z < 0 → χ =ᶠ[𝓝 z] 1) :
    ContDiffOn ℝ ∞ (fun z ↦ (1 - χ z) * toMeromorphicNFOn g U z) U := by
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  by_cases horder : 0 ≤ meromorphicOrderAt g z
  · have hG : AnalyticAt ℂ (toMeromorphicNFOn g U) z := by
      apply ((meromorphicNFOn_toMeromorphicNFOn g U) hz).meromorphicOrderAt_nonneg_iff_analyticAt.mp
      rwa [meromorphicOrderAt_toMeromorphicNFOn hg hz]
    exact (contDiffAt_const.sub hχ.contDiffAt).mul (hG.contDiffAt.restrict_scalars ℝ)
  · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [hpoles z hz (lt_of_not_ge horder)] with y hy
    simp only [Pi.one_apply] at hy
    simp only [hy, sub_self, zero_mul]

/-- The complex exterior-derivative density of a cutoff times a holomorphic coefficient.
Tag: RiemannRochRes. -/
theorem b4c_residue_d_eta_local {χ G : ℂ → ℂ} {z : ℂ}
    (hχ : DifferentiableAt ℝ χ z) (hG : AnalyticAt ℂ G z) :
    Complex.I * fderiv ℝ (fun y ↦ (1 - χ y) * G y) z 1 -
        fderiv ℝ (fun y ↦ (1 - χ y) * G y) z Complex.I =
      -(Complex.I * fderiv ℝ χ z 1 - fderiv ℝ χ z Complex.I) * G z := by
  have hGc : DifferentiableAt ℂ G z := hG.differentiableAt
  have hGr : DifferentiableAt ℝ G z := hGc.restrictScalars ℝ
  have hCR : fderiv ℝ G z Complex.I = Complex.I * fderiv ℝ G z 1 := by
    rw [hGc.fderiv_restrictScalars ℝ]
    change fderiv ℂ G z Complex.I = Complex.I * fderiv ℂ G z 1
    simpa only [smul_eq_mul, mul_one] using (fderiv ℂ G z).map_smul Complex.I (1 : ℂ)
  have hcut : DifferentiableAt ℝ (fun y : ℂ ↦ 1 - χ y) z :=
    (differentiableAt_const (1 : ℂ)).sub hχ
  have hdcut : fderiv ℝ (fun y : ℂ ↦ 1 - χ y) z = -fderiv ℝ χ z := by
    simpa using fderiv_fun_sub (differentiableAt_const (1 : ℂ)) hχ
  rw [fderiv_fun_mul hcut hGr, hdcut]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.neg_apply, fderiv_const, ContinuousLinearMap.zero_apply,
    zero_sub, smul_eq_mul]
  rw [hCR]
  ring

section ResidueDerivative
attribute [local instance] b3Forms_isManifold_real

/-- The derivative of the normalized cutoff form is its multiplier derivative times the
meromorphic coefficient, including at poles where the multiplier vanishes locally.
Tag: RiemannRochRes. -/
theorem b4c_residue_d_multiplier (hE : Module.finrank ℂ E = 1)
    (w : b4c_MeroForm E C hE) (μ : C → ℝ)
    (hμ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ μ)
    (hpoles : ∀ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 < 0 → μ =ᶠ[𝓝 x] 0)
    (P : ℂ →L[ℝ] ℝ) (x : C) :
    let m : ℂ → ℂ := fun τ ↦
      (μ ((chartAt E x).symm (chartAt E x x + b4cov_lineEquiv hE τ)) : ℂ)
    b3Forms_d (b4c_residue_realForm hE
      (fun v ↦ (μ v.proj : ℂ) * b4c_residue_normalizedForm hE w v) P) x
        ![b4cov_lineEquiv hE 1, b4cov_lineEquiv hE Complex.I] =
      P ((Complex.I * fderiv ℝ m 0 1 - fderiv ℝ m 0 Complex.I) *
        HurwitzPrymRR_loc hE (b4c_residue_normalizedForm hE w) x 0) := by
  dsimp only
  let L := b4cov_lineEquiv hE
  let e := chartAt E x
  let m : ℂ → ℂ := fun τ ↦ (μ (e.symm (e x + L τ)) : ℂ)
  let G := HurwitzPrymRR_loc hE (b4c_residue_normalizedForm hE w) x
  have hlinear : HurwitzPrymRR_IsLinear
      (fun v ↦ (μ v.proj : ℂ) * b4c_residue_normalizedForm hE w v) := by
    intro y a v v'
    change (μ y : ℂ) * b4c_residue_normalizedForm hE w ⟨y, a • v + v'⟩ = _
    rw [b4c_residue_normalizedForm_linear hE w y a v v']
    change (μ y : ℂ) * (a * _ + _) = a * ((μ y : ℂ) * _) + (μ y : ℂ) * _
    ring
  rw [b4c_residue_realForm_derivative hE _ hlinear P
    (b4c_residue_cutoff_coefficient_smooth hE w μ hμ hpoles)]
  change P (Complex.I * fderiv ℝ (fun τ ↦ m τ * G τ) 0 1 -
    fderiv ℝ (fun τ ↦ m τ * G τ) 0 Complex.I) =
    P ((Complex.I * fderiv ℝ m 0 1 - fderiv ℝ m 0 Complex.I) * G 0)
  apply congrArg P
  by_cases horder : 0 ≤ meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0
  · have hG : AnalyticAt ℂ G 0 := b4c_residue_normalizedForm_analytic hE w x horder
    have hA : ContDiffAt ℝ ∞ (fun τ : ℂ ↦ e x + L τ) 0 :=
      contDiffAt_const.add (L.contDiff.restrict_scalars ℝ).contDiffAt
    have ht : e x ∈ e.target := e.map_source (mem_chart_source E x)
    have hchart : ContDiffAt ℝ ∞ (μ ∘ e.symm) (e x) :=
      ((b3Forms_isSmooth_fun_iff μ).mp (b3Forms_isSmooth_fun hμ) x).contDiffAt
        (e.open_target.mem_nhds ht)
    have hchart' : ContDiffAt ℝ ∞ (μ ∘ e.symm) (e x + L 0) := by
      simpa only [map_zero, add_zero] using hchart
    have hμA := hchart'.comp 0 hA
    have hm : ContDiffAt ℝ ∞ m 0 :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp 0 hμA
    have h := b4c_residue_d_eta_local (differentiableAt_const (1 : ℂ) |>.sub
      (hm.differentiableAt (by simp))) hG
    have heq : (fun y ↦ (1 - (1 - m y)) * G y) = (fun y ↦ m y * G y) := by
      funext y; ring
    simp only [Pi.sub_def] at h
    rw [heq] at h
    have hd : fderiv ℝ (fun y ↦ 1 - m y) 0 = -fderiv ℝ m 0 := by
      simpa using fderiv_fun_sub (differentiableAt_const (1 : ℂ))
        (hm.differentiableAt (by simp))
    rw [hd] at h
    simpa only [ContinuousLinearMap.neg_apply, mul_neg, neg_sub_neg, neg_sub] using h
  · have ht : e x ∈ e.target := e.map_source (mem_chart_source E x)
    have hT : Tendsto (fun τ : ℂ ↦ e.symm (e x + L τ)) (𝓝 0) (𝓝 x) := by
      have h := (e.continuousAt_symm ht).tendsto
      rw [e.left_inv (mem_chart_source E x)] at h
      apply h.comp
      have hA : ContinuousAt (fun τ : ℂ ↦ e x + L τ) 0 :=
        continuousAt_const.add L.continuous.continuousAt
      simpa only [map_zero, add_zero] using hA.tendsto
    have hm : m =ᶠ[𝓝 0] 0 := by
      filter_upwards [hT.eventually (hpoles x (lt_of_not_ge horder))] with τ hτ
      change (μ (e.symm (e x + L τ)) : ℂ) = 0
      simp only [Pi.zero_apply] at hτ
      simp only [hτ, Complex.ofReal_zero]
    have hmG : (fun τ ↦ m τ * G τ) =ᶠ[𝓝 0] 0 := by
      filter_upwards [hm] with τ hτ
      simp only [hτ, Pi.zero_apply, zero_mul]
    rw [hmG.fderiv_eq, hm.fderiv_eq]
    simp
end ResidueDerivative

/-- A smooth radial profile with transition between the two specified radii.
Source: Mathlib `Real.smoothTransition`.
Tag: RiemannRochRes. -/
def b4c_residue_profile (a b r : ℝ) : ℝ := Real.smoothTransition ((b - r) / (b - a))

/-- The radial profile is one before its inner radius.
Tag: RiemannRochRes. -/
theorem b4c_residue_profile_one {a b r : ℝ} (hab : a < b) (hr : r ≤ a) :
    b4c_residue_profile a b r = 1 := by
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ (sub_pos.mpr hab)).mpr
  linarith

/-- The radial profile vanishes after its outer radius.
Tag: RiemannRochRes. -/
theorem b4c_residue_profile_zero {a b r : ℝ} (hab : a < b) (hr : b ≤ r) :
    b4c_residue_profile a b r = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) (sub_pos.mpr hab).le

/-- The radial profile is smooth on the real line.
Tag: RiemannRochRes. -/
theorem b4c_residue_profile_smooth (a b : ℝ) : ContDiff ℝ ∞ (b4c_residue_profile a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const (b - a))

/-- The profile derivative vanishes outside the transition interval.
Tag: RiemannRochRes. -/
theorem b4c_residue_profile_deriv {a b r : ℝ} (hab : a < b) (hr : r ∉ Set.Icc a b) :
    deriv (b4c_residue_profile a b) r = 0 := by
  have hr' : r < a ∨ b < r := by
    simpa only [Set.mem_Icc, not_and_or, not_le] using hr
  rcases hr' with hr | hr
  · have heq : b4c_residue_profile a b =ᶠ[𝓝 r] fun _ ↦ (1 : ℝ) := by
      filter_upwards [gt_mem_nhds hr] with t ht
      exact b4c_residue_profile_one hab ht.le
    rw [heq.deriv_eq, deriv_const]
  · have heq : b4c_residue_profile a b =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) := by
      filter_upwards [lt_mem_nhds hr] with t ht
      exact b4c_residue_profile_zero hab ht.le
    rw [heq.deriv_eq, deriv_const]

/-- The radial cutoff is one on a neighborhood of the origin.
Tag: RiemannRochRes. -/
theorem b4c_residue_profile_radial_one {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (fun z : ℂ ↦ b4c_residue_profile a b ‖z‖) =ᶠ[𝓝 0] fun _ ↦ (1 : ℝ) := by
  have hnorm : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ < a := by
    have h : Tendsto (norm : ℂ → ℝ) (𝓝 0) (𝓝 0) := by
      simpa only [norm_zero] using continuous_norm.tendsto (0 : ℂ)
    exact h.eventually (gt_mem_nhds ha)
  filter_upwards [hnorm] with z hz
  exact b4c_residue_profile_one hab hz.le


end HodgeLean.Foundations.Program
