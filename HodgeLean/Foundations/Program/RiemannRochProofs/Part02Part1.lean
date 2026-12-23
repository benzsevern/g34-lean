module

public import HodgeLean.Foundations.Program.RiemannRochProofs.Part01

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

/-- The radial cutoff is smooth even at the origin.
Tag: RiemannRochRes. -/
theorem b4c_residue_profile_radial_smooth {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ContDiff ℝ ∞ (fun z : ℂ ↦ b4c_residue_profile a b ‖z‖) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z = 0
  · subst z
    exact contDiffAt_const.congr_of_eventuallyEq (b4c_residue_profile_radial_one ha hab)
  · exact (b4c_residue_profile_smooth a b).contDiffAt.comp z (contDiffAt_norm ℝ hz)

/-- The radial cutoff is supported in its outer disc.
Tag: RiemannRochRes. -/
theorem b4c_residue_profile_radial_support {a b : ℝ} (hab : a < b) :
    tsupport (fun z : ℂ ↦ b4c_residue_profile a b ‖z‖) ⊆ Metric.closedBall 0 b := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hn
  exact hz (b4c_residue_profile_zero hab (le_of_lt (lt_of_not_ge hn)))

/-- The radial cutoff has compact support.
Tag: RiemannRochRes. -/
theorem b4c_residue_profile_radial_compact {a b : ℝ} (hab : a < b) :
    HasCompactSupport (fun z : ℂ ↦ b4c_residue_profile a b ‖z‖) :=
  (isCompact_closedBall (0 : ℂ) b).of_isClosed_subset (isClosed_tsupport _)
    (b4c_residue_profile_radial_support hab)
/-- A radial cutoff has the complex differential density used by polar residue integration.
Tag: RiemannRochRes. -/
theorem b4c_residue_radial_derivative {φ : ℝ → ℝ} {z : ℂ}
    (hφ : DifferentiableAt ℝ φ ‖z‖) (hz : z ≠ 0) :
    Complex.I * fderiv ℝ (fun y : ℂ ↦ (φ ‖y‖ : ℂ)) z 1 -
      fderiv ℝ (fun y : ℂ ↦ (φ ‖y‖ : ℂ)) z Complex.I =
      ((deriv φ ‖z‖ : ℝ) : ℂ) * (z * Complex.I / ‖z‖) := by
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hsq := (hasFDerivAt_id z).norm_sq
  have hnorm := hsq.sqrt (pow_ne_zero 2 hn)
  simp only [Real.sqrt_sq (norm_nonneg _)] at hnorm
  have h := Complex.ofRealCLM.hasFDerivAt.comp z
    (hφ.hasDerivAt.comp_hasFDerivAt z hnorm)
  have hf := h.fderiv
  change Complex.I * (fderiv ℝ (Complex.ofRealCLM ∘ φ ∘ norm) z) 1 -
    (fderiv ℝ (Complex.ofRealCLM ∘ φ ∘ norm) z) Complex.I = _
  rw [hf]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, id_eq, innerSL_apply_apply, Complex.inner,
    smul_eq_mul, Complex.ofRealCLM_apply]
  apply Complex.ext <;> simp <;> field_simp [hn] <;> ring_nf <;> simp
/-- Every sufficiently small circle around a meromorphic germ computes its residue.
Tag: RiemannRochRes. -/
theorem b4c_residue_local_circle {g : ℂ → ℂ} (hg : MeromorphicAt g 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ R : ℝ, 0 < R → R < r →
      circleIntegral g 0 R = 2 * (Real.pi : ℂ) * Complex.I * residue g 0 := by
  have hA : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → AnalyticAt ℂ g z := by
    simpa only [eventually_nhdsWithin_iff, mem_compl_singleton_iff] using hg.eventually_analyticAt
  obtain ⟨r, hr, hA⟩ := Metric.eventually_nhds_iff.mp hA
  refine ⟨r, hr, ?_⟩
  intro R hR hRr
  have hlocal : ∀ z ∈ Metric.closedBall (0 : ℂ) R, z ≠ 0 → AnalyticAt ℂ g z := by
    intro z hz hne
    exact hA ((Metric.mem_closedBall.mp hz).trans_lt hRr) hne
  have hmero : MeromorphicOn g (Metric.closedBall 0 R) := by
    intro z hz
    by_cases h : z = 0
    · subst z; exact hg
    · exact (hlocal z hz h).meromorphicAt
  have h := classicalResidueTheorem_circle_of_meromorphicOrderAt_neg hR {0} hmero
    (by simpa using hR) (by
      intro z hz hneg
      by_contra hnot
      have hne : z ≠ 0 := by simpa using hnot
      exact (not_lt_of_ge (hlocal z hz hne).meromorphicOrderAt_nonneg) hneg)
  simpa using h

/-- The angular integral in polar coordinates agrees with the oriented circle integral.
Tag: RiemannRochRes. -/
theorem b4c_residue_circle_polar (g : ℂ → ℂ) (r : ℝ) :
    (∫ θ in Set.Ioo (-Real.pi) Real.pi,
      (Complex.polarCoord.symm (r, θ) * Complex.I) *
        g (Complex.polarCoord.symm (r, θ))) = circleIntegral g 0 r := by
  have hcoord : ∀ θ : ℝ, Complex.polarCoord.symm (r, θ) = circleMap 0 r θ := by
    intro θ
    simp [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I]
  simp_rw [hcoord]
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  have hper : Function.Periodic
      (fun θ ↦ (circleMap 0 r θ * Complex.I) * g (circleMap 0 r θ)) (2 * Real.pi) := by
    intro θ
    dsimp only
    rw [periodic_circleMap 0 r θ]
  have heq := hper.intervalIntegral_add_eq (-Real.pi) 0
  have hends : -Real.pi + 2 * Real.pi = Real.pi := by ring
  simpa only [hends, zero_add, circleIntegral, deriv_circleMap, smul_eq_mul] using heq

/-- Polar integration of the planar density associated to a radial cutoff.
Tag: RiemannRochRes. -/
theorem b4c_residue_area_radial (g : ℂ → ℂ) (q : ℝ → ℝ) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (hq : ∀ r ∉ Set.Icc a b, q r = 0)
    (hF : Continuous (fun z : ℂ ↦ (q ‖z‖ : ℂ) *
      (z * Complex.I / (‖z‖ : ℂ)) * g z)) :
    (∫ z : ℂ, (q ‖z‖ : ℂ) * (z * Complex.I / (‖z‖ : ℂ)) * g z) =
      ∫ r in a..b, (q r : ℂ) * circleIntegral g 0 r := by
  let F : ℂ → ℂ := fun z ↦ (q ‖z‖ : ℂ) * (z * Complex.I / (‖z‖ : ℂ)) * g z
  let f : ℝ × ℝ → ℂ := fun p ↦ p.1 • F (Complex.polarCoord.symm p)
  have hpc : Continuous (Complex.polarCoord.symm : ℝ × ℝ → ℂ) := by
    change Continuous (fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p)
    simp_rw [Complex.polarCoord_symm_apply]
    fun_prop
  have hfc : Continuous f := continuous_fst.smul (hF.comp hpc)
  have hint : IntegrableOn f (Set.Ioi 0 ×ˢ Set.Ioo (-Real.pi) Real.pi)
      (volume.prod volume) := by
    have hc : IntegrableOn f (Set.Icc a b ×ˢ Set.Icc (-Real.pi) Real.pi)
        (volume.prod volume) :=
      hfc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    refine hc.of_forall_sdiff_eq_zero (measurableSet_Ioi.prod measurableSet_Ioo) ?_
    rintro ⟨r, θ⟩ ⟨⟨hr, hθ⟩, hn⟩
    change 0 < r at hr
    have hrab : r ∉ Set.Icc a b := fun h ↦ hn ⟨h, hθ.1.le, hθ.2.le⟩
    simp only [f, F, Complex.norm_polarCoord_symm, abs_of_pos hr, hq r hrab,
      Complex.ofReal_zero, zero_mul, smul_zero]
  have hpoint (r : ℝ) (hr : 0 < r) (θ : ℝ) : f (r, θ) =
      (q r : ℂ) * ((Complex.polarCoord.symm (r, θ) * Complex.I) *
        g (Complex.polarCoord.symm (r, θ))) := by
    have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    simp only [f, F, Complex.norm_polarCoord_symm, abs_of_pos hr, Complex.real_smul]
    field_simp
    <;> ring
  have hinner : ∀ r ∈ Set.Ioi (0 : ℝ),
      (∫ θ in Set.Ioo (-Real.pi) Real.pi, f (r, θ)) =
        (q r : ℂ) * circleIntegral g 0 r := by
    intro r hr
    simp_rw [hpoint r hr]
    rw [integral_const_mul, b4c_residue_circle_polar]
  change (∫ z, F z) = _
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  change (∫ p in Set.Ioi 0 ×ˢ Set.Ioo (-Real.pi) Real.pi, f p) = _
  rw [Measure.volume_eq_prod, setIntegral_prod f hint,
    setIntegral_congr_fun measurableSet_Ioi hinner]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (show Set.Icc a b ⊆ Set.Ioi (0 : ℝ) from fun r hr ↦ ha.trans_le hr.1)
    (fun r hr ↦ by simp only [hq r hr.2, Complex.ofReal_zero, zero_mul]),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]

/-- Integrating a radial cutoff derivative against the small-circle integrals gives the
negative residue contribution.
Tag: RiemannRochRes. -/
theorem b4c_residue_local_radial {g : ℂ → ℂ} (hg : MeromorphicAt g 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a b : ℝ) (φ : ℝ → ℝ),
      0 < a → a < b → b < r → ContDiff ℝ 1 φ → φ a = 1 → φ b = 0 →
      (∫ t in a..b, ((deriv φ t : ℝ) : ℂ) * circleIntegral g 0 t) =
        -(2 * (Real.pi : ℂ) * Complex.I * residue g 0) := by
  obtain ⟨r, hr, hcirc⟩ := b4c_residue_local_circle hg
  refine ⟨r, hr, ?_⟩
  intro a b φ ha hab hbr hφ hφa hφb
  have hint : (∫ t in a..b, ((deriv φ t : ℝ) : ℂ)) = -1 := by
    rw [intervalIntegral.integral_ofReal,
      intervalIntegral.integral_deriv_eq_sub (fun t _ ↦ hφ.differentiable one_ne_zero t)
        (hφ.continuous_deriv_one.intervalIntegrable a b), hφa, hφb]
    norm_num
  calc
    (∫ t in a..b, ((deriv φ t : ℝ) : ℂ) * circleIntegral g 0 t) =
        ∫ t in a..b, ((deriv φ t : ℝ) : ℂ) *
          (2 * (Real.pi : ℂ) * Complex.I * residue g 0) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hab.le] at ht
      dsimp only
      rw [hcirc t (ha.trans_le ht.1) (ht.2.trans_lt hbr)]
    _ = -(2 * (Real.pi : ℂ) * Complex.I * residue g 0) := by
      rw [intervalIntegral.integral_mul_const, hint, neg_one_mul]

/-- The planar radial-cutoff density integrates to the negative residue contribution.
Tag: RiemannRochRes. -/
theorem b4c_residue_local {g : ℂ → ℂ} (hg : MeromorphicAt g 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a b : ℝ) (φ : ℝ → ℝ),
      0 < a → a < b → b < r → ContDiff ℝ 1 φ → φ a = 1 → φ b = 0 →
      (∀ t ∉ Set.Icc a b, deriv φ t = 0) →
      (∫ z : ℂ, ((deriv φ ‖z‖ : ℝ) : ℂ) *
        (z * Complex.I / (‖z‖ : ℂ)) * g z) =
          -(2 * (Real.pi : ℂ) * Complex.I * residue g 0) := by
  have hA : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → AnalyticAt ℂ g z := by
    simpa only [eventually_nhdsWithin_iff, mem_compl_singleton_iff] using hg.eventually_analyticAt
  obtain ⟨ε, hε, hA⟩ := Metric.eventually_nhds_iff.mp hA
  obtain ⟨r, hr, hradial⟩ := b4c_residue_local_radial hg
  refine ⟨min r ε, lt_min hr hε, ?_⟩
  intro a b φ ha hab hbr hφ hφa hφb hq
  have hF : Continuous (fun z : ℂ ↦ ((deriv φ ‖z‖ : ℝ) : ℂ) *
      (z * Complex.I / (‖z‖ : ℂ)) * g z) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : ‖z‖ ∈ Set.Icc a b
    · have hzpos : 0 < ‖z‖ := ha.trans_le hz.1
      have hzne : z ≠ 0 := norm_pos_iff.mp hzpos
      have hgz : AnalyticAt ℂ g z :=
        hA (by simpa only [dist_zero_right] using
          hz.2.trans_lt (hbr.trans_le (min_le_right r ε))) hzne
      have hdc : Continuous (fun y : ℂ ↦ ((deriv φ ‖y‖ : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (hφ.continuous_deriv_one.comp continuous_norm)
      have hnc : Continuous (fun y : ℂ ↦ (‖y‖ : ℂ)) :=
        Complex.continuous_ofReal.comp continuous_norm
      have hnz : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hzpos.ne'
      exact (hdc.continuousAt.mul ((continuousAt_id.mul continuousAt_const).div
        hnc.continuousAt hnz)).mul hgz.continuousAt
    · apply (continuousAt_const : ContinuousAt (fun _ : ℂ ↦ (0 : ℂ)) z).congr_of_eventuallyEq
      have hn : ∀ᶠ y in 𝓝 z, ‖y‖ ∉ Set.Icc a b :=
        (isClosed_Icc.isOpen_compl.preimage continuous_norm).mem_nhds hz
      filter_upwards [hn] with y hy
      simp only [hq _ hy, Complex.ofReal_zero, zero_mul]
  rw [b4c_residue_area_radial g (deriv φ) ha hab hq hF]
  exact hradial a b φ ha hab (hbr.trans_le (min_le_left r ε)) hφ hφa hφb

section ResidueLocalAssembly
attribute [local instance] b3Forms_isManifold_real

/-- The explicit radial cutoff has the polar derivative density at every point.
Tag: RiemannRochRes. -/
theorem b4c_residue_profile_density {a b : ℝ} (ha : 0 < a) (hab : a < b) (z : ℂ) :
    Complex.I * fderiv ℝ (fun y : ℂ ↦ (b4c_residue_profile a b ‖y‖ : ℂ)) z 1 -
      fderiv ℝ (fun y : ℂ ↦ (b4c_residue_profile a b ‖y‖ : ℂ)) z Complex.I =
      ((deriv (b4c_residue_profile a b) ‖z‖ : ℝ) : ℂ) *
        (z * Complex.I / ‖z‖) := by
  by_cases hz : z = 0
  · subst z
    have heq : (fun y : ℂ ↦ (b4c_residue_profile a b ‖y‖ : ℂ)) =ᶠ[𝓝 0]
        fun _ ↦ (1 : ℂ) := by
      filter_upwards [b4c_residue_profile_radial_one ha hab] with y hy
      simp only [hy, Complex.ofReal_one]
    rw [heq.fderiv_eq]
    simp
  · exact b4c_residue_radial_derivative
      ((b4c_residue_profile_smooth a b).differentiable (by simp) ‖z‖) hz

/-- The planar derivative of the explicit radial cutoff integrates to the meromorphic residue.
Tag: RiemannRochRes. -/
theorem b4c_residue_local_cutoff {g : ℂ → ℂ} (hg : MeromorphicAt g 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a b : ℝ), 0 < a → a < b → b < r →
      (∫ z : ℂ,
        (Complex.I * fderiv ℝ (fun y : ℂ ↦ (b4c_residue_profile a b ‖y‖ : ℂ)) z 1 -
          fderiv ℝ (fun y : ℂ ↦ (b4c_residue_profile a b ‖y‖ : ℂ)) z Complex.I) * g z) =
            -(2 * (Real.pi : ℂ) * Complex.I * residue g 0) := by
  obtain ⟨r, hr, hlocal⟩ := b4c_residue_local hg
  refine ⟨r, hr, ?_⟩
  intro a b ha hab hbr
  simp_rw [b4c_residue_profile_density ha hab]
  exact hlocal a b (b4c_residue_profile a b) ha hab hbr
    ((b4c_residue_profile_smooth a b).of_le (by simp))
    (b4c_residue_profile_one hab le_rfl) (b4c_residue_profile_zero hab le_rfl)
    (fun t ht ↦ b4c_residue_profile_deriv hab ht)
/-- Stokes applied to the smooth normalized global cutoff form.
Tag: RiemannRochRes. -/
theorem b4c_residue_stokes_global [T2Space C] [CompactSpace C]
    [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
    (hE : Module.finrank ℂ E = 1) (w : b4c_MeroForm E C hE) (μ : C → ℝ)
    (hμ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ μ)
    (hpoles : ∀ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 < 0 → μ =ᶠ[𝓝 x] 0)
    (P : ℂ →L[ℝ] ℝ) :
    b3Forms_integral (b4c_residue_basis hE) (b3Forms_d (b4c_residue_realForm hE
      (fun v ↦ (μ v.proj : ℂ) * b4c_residue_normalizedForm hE w v) P)) = 0 :=
  b3Forms_integral_d_eq_zero b3Forms_oriented_complex (b4c_residue_basis hE)
    (b4c_residue_smooth_global hE w μ hμ hpoles P)

/-- Radial chart cutoffs can be chosen inside any neighborhood and below any radius bound.
Tag: RiemannRochRes. -/
theorem b4c_residue_radial_cutoff_at [T2Space C]
    (hE : Module.finrank ℂ E = 1) (x : C) {U : Set C}
    (hU : U ∈ 𝓝 x) {r : ℝ} (hr : 0 < r) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < r ∧
      let χ := b4c_residue_chartFunction hE x (fun z ↦ b4c_residue_profile a b ‖z‖)
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ χ ∧ HasCompactSupport χ ∧
        tsupport χ ⊆ U ∩ (chartAt E x).source ∧
        (χ =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ)) ∧
        ∀ z : ℂ, ‖z‖ ≤ b →
          chartAt E x x + b4cov_lineEquiv hE z ∈ (chartAt E x).target ∧
            (chartAt E x).symm (chartAt E x x + b4cov_lineEquiv hE z) ∈ U := by
  let e := chartAt E x
  let L := b4cov_lineEquiv hE
  let A : ℂ → E := fun z ↦ e x + L z
  have hx : x ∈ e.source := mem_chart_source E x
  have hAx : A 0 = e x := by simp [A]
  have hA : ContinuousAt A 0 := continuousAt_const.add L.continuous.continuousAt
  have ht : ∀ᶠ z in 𝓝 (0 : ℂ), A z ∈ e.target := by
    apply hA.preimage_mem_nhds
    rw [hAx]
    exact e.open_target.mem_nhds (e.map_source hx)
  have hT : Tendsto (fun z ↦ e.symm (A z)) (𝓝 0) (𝓝 x) := by
    have h := (e.continuousAt_symm (e.map_source hx)).tendsto
    rw [e.left_inv hx] at h
    exact h.comp (hAx ▸ hA.tendsto)
  obtain ⟨ε, hε, heps⟩ := Metric.eventually_nhds_iff.mp (ht.and (hT.eventually hU))
  let b := min ε r / 2
  let a := b / 2
  have hb : 0 < b := div_pos (lt_min hε hr) (by norm_num)
  have ha : 0 < a := div_pos hb (by norm_num)
  have hab : a < b := by dsimp [a]; linarith
  have hbε : b < ε := by dsimp [b]; have := min_le_left ε r; linarith
  have hbr : b < r := by dsimp [b]; have := min_le_right ε r; linarith
  let g : ℂ → ℝ := fun z ↦ b4c_residue_profile a b ‖z‖
  have hg : ∀ z ∈ tsupport g, A z ∈ e.target ∧ e.symm (A z) ∈ U := by
    intro z hz
    apply heps
    have hz' := b4c_residue_profile_radial_support hab hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz'
    simpa only [dist_zero_right] using hz'.trans_lt hbε
  have hgc : HasCompactSupport g := b4c_residue_profile_radial_compact hab
  have hs := b4c_residue_chartFunction_support hE x g hgc (fun z hz ↦ (hg z hz).1)
  refine ⟨a, b, ha, hab, hbr,
    b4c_residue_chartFunction_smooth hE x g (b4c_residue_profile_radial_smooth ha hab)
      hgc (fun z hz ↦ (hg z hz).1), hs.1, ?_,
    b4c_residue_chartFunction_one hE x g (b4c_residue_profile_radial_one ha hab), ?_⟩
  · intro y hy
    refine ⟨?_, hs.2.1 hy⟩
    obtain ⟨u, ⟨z, hz, rfl⟩, rfl⟩ := hs.2.2 hy
    exact (hg z hz).2
  · intro z hz
    apply heps
    simpa only [dist_zero_right] using hz.trans_lt hbε

/-- A finite set have pairwise disjoint radial chart cutoffs with prescribed radius bounds.
Tag: RiemannRochRes. -/
theorem b4c_residue_radial_cutoffs [T2Space C]
    (hE : Module.finrank ℂ E = 1) (s : Set C) (hs : s.Finite)
    (R : C → ℝ) (hR : ∀ x, 0 < R x) :
    ∃ a b : C → ℝ, (∀ x, 0 < a x ∧ a x < b x ∧ b x < R x) ∧
      let χ := fun x ↦ b4c_residue_chartFunction hE x
        (fun z ↦ b4c_residue_profile (a x) (b x) ‖z‖)
      (∀ x, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (χ x)) ∧
      (∀ x, HasCompactSupport (χ x)) ∧
      (∀ x, tsupport (χ x) ⊆ (chartAt E x).source) ∧
      (∀ x, χ x =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ)) ∧
      s.PairwiseDisjoint (fun x ↦ tsupport (χ x)) ∧
      ∀ x z, ‖z‖ ≤ b x → chartAt E x x + b4cov_lineEquiv hE z ∈ (chartAt E x).target := by
  classical
  obtain ⟨U, hU, hd⟩ := hs.t2_separation
  have hcut := fun x ↦ b4c_residue_radial_cutoff_at hE x
    ((hU x).2.mem_nhds (hU x).1) (hR x)
  choose a b ha hab hbR hsm hc hsub hone hball using hcut
  refine ⟨a, b, fun x ↦ ⟨ha x, hab x, hbR x⟩, hsm, hc,
    fun x ↦ (hsub x).trans inter_subset_right, hone, ?_, fun x z hz ↦ (hball x z hz).1⟩
  intro x hx y hy hxy
  exact (hd hx hy hxy).mono ((hsub x).trans inter_subset_left)
    ((hsub y).trans inter_subset_left)

/-- A finite family equal to one in sum on the support localizes a top-form integral.
Tag: RiemannRochRes. -/
theorem b4c_residue_integral_localize [T2Space C] [CompactSpace C]
    [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
    (hE : Module.finrank ℂ E = 1) (s : Finset C) (χ : C → C → ℝ)
    (hχ : ∀ i ∈ s, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (χ i))
    (hchart : ∀ i ∈ s, tsupport (χ i) ⊆ (chartAt E i).source)
    (α : C → E [⋀^Fin 2]→L[ℝ] ℝ) (hα : b3Forms_IsSmooth α)
    (hpartition : ∀ x, α x ≠ 0 → ∑ i ∈ s, χ i x = 1) :
    b3Forms_integral (b4c_residue_basis hE) α =
      ∑ i ∈ s, b3Forms_chartIntegral (b4c_residue_basis hE) i
        (b3Forms_smulFun (χ i) α) := by
  have heq : α = ∑ i ∈ s, b3Forms_smulFun (χ i) α := by
    funext x
    simp only [Finset.sum_apply, b3Forms_smulFun, ← Finset.sum_smul]
    by_cases hx : α x = 0
    · simp [hx]
    · rw [hpartition x hx, one_smul]
  calc
    _ = b3Forms_integral (b4c_residue_basis hE)
        (∑ i ∈ s, b3Forms_smulFun (χ i) α) := congrArg _ heq
    _ = ∑ i ∈ s, b3Forms_integral (b4c_residue_basis hE)
        (b3Forms_smulFun (χ i) α) :=
      b3Forms_integral_finsetSum _ s (fun i hi ↦ hα.smulFun (hχ i hi))
    _ = _ := Finset.sum_congr rfl fun i hi ↦
      b3Forms_integral_eq_chartIntegral _ b3Forms_oriented_complex
        (hα.smulFun (hχ i hi))
        ((b3Forms_tsupport_smulFun_subset_left _ _).trans (hchart i hi))

/-- The cutoff derivative vanishes wherever its multiplier is locally constant.
Tag: RiemannRochRes. -/
theorem b4c_residue_d_eq_zero_of_constant
    (hE : Module.finrank ℂ E = 1) (w : b4c_MeroForm E C hE) (μ : C → ℝ)
    (hμ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ μ)
    (hpoles : ∀ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 < 0 → μ =ᶠ[𝓝 x] 0)
    (P : ℂ →L[ℝ] ℝ) {x : C} {c : ℝ} (hx : μ =ᶠ[𝓝 x] fun _ ↦ c) :
    b3Forms_d (b4c_residue_realForm hE
      (fun v ↦ (μ v.proj : ℂ) * b4c_residue_normalizedForm hE w v) P) x = 0 := by
  let α := b3Forms_d (b4c_residue_realForm hE
    (fun v ↦ (μ v.proj : ℂ) * b4c_residue_normalizedForm hE w v) P) x
  have hT : Tendsto (fun z : ℂ ↦ (chartAt E x).symm
      (chartAt E x x + b4cov_lineEquiv hE z)) (𝓝 0) (𝓝 x) := by
    have h := ((chartAt E x).continuousAt_symm
      ((chartAt E x).map_source (mem_chart_source E x))).tendsto
    rw [(chartAt E x).left_inv (mem_chart_source E x)] at h
    apply h.comp
    have hc : ContinuousAt (fun z : ℂ ↦ chartAt E x x + b4cov_lineEquiv hE z) 0 :=
      continuousAt_const.add (b4cov_lineEquiv hE).continuous.continuousAt
    simpa only [map_zero, add_zero] using hc.tendsto
  have hm : (fun z : ℂ ↦ (μ ((chartAt E x).symm
      (chartAt E x x + b4cov_lineEquiv hE z)) : ℂ)) =ᶠ[𝓝 0] fun _ ↦ (c : ℂ) := by
    filter_upwards [hT.eventually hx] with z hz
    rw [hz]
  have hb : α (b4c_residue_basis hE) = 0 := by
    rw [b4c_residue_basis_coe]
    change b3Forms_d _ x _ = 0
    rw [b4c_residue_d_multiplier hE w μ hμ hpoles P x]
    rw [hm.fderiv_eq]
    simp
  have hz := (α.toAlternatingMap.map_basis_eq_zero_iff (b4c_residue_basis hE)).mp hb
  ext v
  exact congrArg (fun f : E [⋀^Fin 2]→ₗ[ℝ] ℝ ↦ f v) hz

/-- The derivative of the complementary cutoff form is supported on the cutoff supports.
Tag: RiemannRochRes. -/
theorem b4c_residue_d_support
    (hE : Module.finrank ℂ E = 1) (w : b4c_MeroForm E C hE)
    (s : Finset C) (χ : C → C → ℝ)
    (hχ : ∀ i ∈ s, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (χ i))
    (hpoles : ∀ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 < 0 →
      (fun y ↦ 1 - ∑ i ∈ s, χ i y) =ᶠ[𝓝 x] 0)
    (P : ℂ →L[ℝ] ℝ) :
    Function.support (b3Forms_d (b4c_residue_realForm hE
      (fun v ↦ ((1 - ∑ i ∈ s, χ i v.proj : ℝ) : ℂ) *
        b4c_residue_normalizedForm hE w v) P)) ⊆ ⋃ i ∈ s, tsupport (χ i) := by
  intro x hx
  by_contra hn
  have hz : ∀ i ∈ s, χ i =ᶠ[𝓝 x] 0 := by
    intro i hi
    apply notMem_tsupport_iff_eventuallyEq.mp
    intro hxi
    exact hn (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, hxi⟩⟩)
  have hzero : (fun y ↦ 1 - ∑ i ∈ s, χ i y) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
    have he : ∀ᶠ y in 𝓝 x, ∀ i ∈ s, χ i y = 0 := by
      simpa only [Filter.eventually_all_finset, Filter.EventuallyEq, Pi.zero_apply] using hz
    filter_upwards [he] with y hy
    simp [Finset.sum_eq_zero hy]
  exact hx (b4c_residue_d_eq_zero_of_constant hE w _
    (contMDiff_const.sub (ContMDiff.sum hχ)) hpoles P hzero)

/-- An outer radial chart cutoff is one on the support of an inner radial cutoff.
Tag: RiemannRochRes. -/
theorem b4c_residue_nested_cutoffs [T2Space C]
    (hE : Module.finrank ℂ E = 1) (x : C) {a b : ℝ}
    (ha : 0 < a) (hab : a < b)
    (hball : ∀ z : ℂ, ‖z‖ ≤ b →
      chartAt E x x + b4cov_lineEquiv hE z ∈ (chartAt E x).target) :
    ∀ y ∈ tsupport (b4c_residue_chartFunction hE x
      (fun z ↦ b4c_residue_profile (a / 2) a ‖z‖)),
      b4c_residue_chartFunction hE x (fun z ↦ b4c_residue_profile a b ‖z‖) y = 1 := by
  have haa : a / 2 < a := by linarith
  have hinner : ∀ z ∈ tsupport (fun z : ℂ ↦ b4c_residue_profile (a / 2) a ‖z‖),
      ‖z‖ ≤ a := by
    intro z hz
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      b4c_residue_profile_radial_support haa hz
  have hs := b4c_residue_chartFunction_support hE x _
    (b4c_residue_profile_radial_compact haa)
    (fun z hz ↦ hball z ((hinner z hz).trans hab.le))
  intro y hy
  obtain ⟨u, ⟨z, hz, rfl⟩, rfl⟩ := hs.2.2 hy
  rw [b4c_residue_chartFunction_coordinates hE x _
    (hball z ((hinner z hz).trans hab.le))]
  exact b4c_residue_profile_one hab (hinner z hz)

/-- Disjoint outer cutoffs sum to one on any union where the corresponding cutoff is one.
Tag: RiemannRochRes. -/
theorem b4c_residue_cutoff_partition {X : Type*} [TopologicalSpace X]
    (s : Finset X) (χ ψ : X → X → ℝ)
    (hd : (s : Set X).PairwiseDisjoint (fun i ↦ tsupport (χ i)))
    (hone : ∀ i ∈ s, ∀ x ∈ tsupport (ψ i), χ i x = 1)
    {x : X} (hx : x ∈ ⋃ i ∈ s, tsupport (ψ i)) :
    ∑ i ∈ s, χ i x = 1 := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  obtain ⟨his, hxi⟩ := Set.mem_iUnion.mp hi
  have hχi := hone i his x hxi
  have hxis : x ∈ tsupport (χ i) := subset_tsupport _ (by simp [hχi])
  calc
    _ = χ i x := Finset.sum_eq_single i (fun j hj hji ↦ by
      by_contra hne
      exact Set.disjoint_left.mp (hd hj his hji) (subset_tsupport _ hne) hxis)
      (fun h ↦ (h his).elim)
    _ = 1 := hχi

/-- Stokes and nested cutoffs give a finite sum of chart integrals equal to zero.
Tag: RiemannRochRes. -/
theorem b4c_residue_stokes_localize [T2Space C] [CompactSpace C]
    [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E]
    (hE : Module.finrank ℂ E = 1) (w : b4c_MeroForm E C hE)
    (s : Finset C) (χ ψ : C → C → ℝ)
    (hχ : ∀ i ∈ s, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (χ i))
    (hψ : ∀ i ∈ s, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (ψ i))
    (hchart : ∀ i ∈ s, tsupport (χ i) ⊆ (chartAt E i).source)
    (hd : (s : Set C).PairwiseDisjoint (fun i ↦ tsupport (χ i)))
    (hone : ∀ i ∈ s, ∀ x ∈ tsupport (ψ i), χ i x = 1)
    (hpoles : ∀ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 < 0 →
      (fun y ↦ 1 - ∑ i ∈ s, ψ i y) =ᶠ[𝓝 x] 0)
    (P : ℂ →L[ℝ] ℝ) :
    ∑ i ∈ s, b3Forms_chartIntegral (b4c_residue_basis hE) i
      (b3Forms_smulFun (χ i) (b3Forms_d (b4c_residue_realForm hE
        (fun v ↦ ((1 - ∑ j ∈ s, ψ j v.proj : ℝ) : ℂ) *
          b4c_residue_normalizedForm hE w v) P))) = 0 := by
  have hμ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun y ↦ 1 - ∑ i ∈ s, ψ i y) :=
    contMDiff_const.sub (ContMDiff.sum hψ)
  rw [← b4c_residue_integral_localize hE s χ hχ hchart _
    (b4c_residue_smooth_global hE w _ hμ hpoles P).d]
  · exact b4c_residue_stokes_global hE w _ hμ hpoles P
  · intro x hx
    exact b4c_residue_cutoff_partition s χ ψ hd hone
      (b4c_residue_d_support hE w s ψ hψ hpoles P hx)

/-- A radial cutoff removes the central singularity in the derivative calculation.
Tag: RiemannRochRes. -/
theorem b4c_residue_radial_product {G : ℂ → ℂ} {a b : ℝ}
    (ha : 0 < a) (hab : a < b) {z : ℂ}
    (hG : z ≠ 0 → AnalyticAt ℂ G z) :
    DifferentiableAt ℝ (fun y : ℂ ↦
      (1 - (b4c_residue_profile a b ‖y‖ : ℂ)) * G y) z ∧
    Complex.I * fderiv ℝ (fun y : ℂ ↦
      (1 - (b4c_residue_profile a b ‖y‖ : ℂ)) * G y) z 1 -
      fderiv ℝ (fun y : ℂ ↦
        (1 - (b4c_residue_profile a b ‖y‖ : ℂ)) * G y) z Complex.I =
      -(((deriv (b4c_residue_profile a b) ‖z‖ : ℝ) : ℂ) *
        (z * Complex.I / ‖z‖) * G z) := by
  by_cases hz : z = 0
  · subst z
    have he : (fun y : ℂ ↦ (1 - (b4c_residue_profile a b ‖y‖ : ℂ)) * G y)
        =ᶠ[𝓝 0] fun _ ↦ (0 : ℂ) := by
      filter_upwards [b4c_residue_profile_radial_one ha hab] with y hy
      simp [hy]
    refine ⟨(differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq he, ?_⟩
    rw [he.fderiv_eq]
    simp
  · have hχ : DifferentiableAt ℝ
        (fun y : ℂ ↦ (b4c_residue_profile a b ‖y‖ : ℂ)) z :=
      (Complex.ofRealCLM.contDiff.comp (b4c_residue_profile_radial_smooth ha hab)).differentiable
        (by simp) z
    refine ⟨((differentiableAt_const (1 : ℂ)).sub hχ).mul
      ((hG hz).differentiableAt.restrictScalars ℝ), ?_⟩
    rw [b4c_residue_d_eta_local hχ (hG hz), b4c_residue_profile_density ha hab, neg_mul]

/-- The radial residue density is integrable when its transition annulus is analytic.
Tag: RiemannRochRes. -/
theorem b4c_residue_density_integrable {G : ℂ → ℂ} {a b : ℝ}
    (ha : 0 < a) (hab : a < b)
    (hG : ∀ z : ℂ, ‖z‖ ∈ Set.Icc a b → AnalyticAt ℂ G z) :
    Integrable (fun z : ℂ ↦ ((deriv (b4c_residue_profile a b) ‖z‖ : ℝ) : ℂ) *
      (z * Complex.I / ‖z‖) * G z) := by
  let F : ℂ → ℂ := fun z ↦ ((deriv (b4c_residue_profile a b) ‖z‖ : ℝ) : ℂ) *
    (z * Complex.I / ‖z‖) * G z
  have hc : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : ‖z‖ ∈ Set.Icc a b
    · have hn : (‖z‖ : ℂ) ≠ 0 := by
        exact_mod_cast (ha.trans_le hz.1).ne'
      have hd : Continuous (fun y : ℂ ↦
          ((deriv (b4c_residue_profile a b) ‖y‖ : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp
          (((b4c_residue_profile_smooth a b).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_deriv_one.comp continuous_norm)
      exact (hd.continuousAt.mul ((continuousAt_id.mul continuousAt_const).div
        (Complex.continuous_ofReal.comp continuous_norm).continuousAt hn)).mul
        (hG z hz).continuousAt
    · apply (continuousAt_const : ContinuousAt (fun _ : ℂ ↦ (0 : ℂ)) z).congr_of_eventuallyEq
      filter_upwards [(isClosed_Icc.isOpen_compl.preimage continuous_norm).mem_nhds hz] with y hy
      simp only [F, b4c_residue_profile_deriv hab hy, Complex.ofReal_zero, zero_mul]
  have hs : HasCompactSupport F := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) b)
    intro z hz
    have hnorm : b < ‖z‖ := by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hz
    simp only [F, b4c_residue_profile_deriv hab
      (show ‖z‖ ∉ Set.Icc a b from fun h ↦ (not_le.mpr hnorm) h.2),
      Complex.ofReal_zero, zero_mul]
  exact hc.integrable_of_hasCompactSupport hs

/-- On an outer cutoff support, the complementary multiplier has only its own inner term.
Tag: RiemannRochRes. -/
theorem b4c_residue_multiplier_germ {X : Type*} [TopologicalSpace X]
    (s : Finset X) (χ ψ : X → X → ℝ)
    (hd : (s : Set X).PairwiseDisjoint (fun i ↦ tsupport (χ i)))
    (hone : ∀ i ∈ s, ∀ x ∈ tsupport (ψ i), χ i x = 1)
    {i : X} (hi : i ∈ s) {x : X} (hx : x ∈ tsupport (χ i)) :
    (fun y ↦ 1 - ∑ j ∈ s, ψ j y) =ᶠ[𝓝 x] fun y ↦ 1 - ψ i y := by
  have hz : ∀ j ∈ s, j ≠ i → ψ j =ᶠ[𝓝 x] 0 := by
    intro j hj hji
    apply notMem_tsupport_iff_eventuallyEq.mp
    intro hxj
    have hχj : x ∈ tsupport (χ j) := subset_tsupport _ (by simp [hone j hj x hxj])
    exact Set.disjoint_left.mp (hd hj hi hji) hχj hx
  have he : ∀ᶠ y in 𝓝 x, ∀ j ∈ s, j ≠ i → ψ j y = 0 := by
    simpa only [Filter.eventually_all_finset, Filter.eventually_all,
      Filter.EventuallyEq, Pi.zero_apply] using hz
  filter_upwards [he] with y hy
  rw [Finset.sum_eq_single i (fun j hj hji ↦ hy j hj hji) (fun hn ↦ (hn hi).elim)]

/-- The scalar coefficient inherits a radial multiplier germ inside a chart.
Tag: RiemannRochRes. -/
theorem b4c_residue_coefficient_germ
    (hE : Module.finrank ℂ E = 1) (w : b4c_MeroForm E C hE)
    (μ : C → ℝ) (x : C) (a b : ℝ) {z : ℂ}
    (hz : chartAt E x x + b4cov_lineEquiv hE z ∈ (chartAt E x).target)
    (hμ : μ =ᶠ[𝓝 ((chartAt E x).symm (chartAt E x x + b4cov_lineEquiv hE z))]
      fun y ↦ 1 - b4c_residue_chartFunction hE x
        (fun t ↦ b4c_residue_profile a b ‖t‖) y) :
    HurwitzPrymRR_loc hE
      (fun v ↦ (μ v.proj : ℂ) * b4c_residue_normalizedForm hE w v) x =ᶠ[𝓝 z]
      fun t ↦ (1 - (b4c_residue_profile a b ‖t‖ : ℂ)) *
        HurwitzPrymRR_loc hE (b4c_residue_normalizedForm hE w) x t := by
  let A : ℂ → E := fun t ↦ chartAt E x x + b4cov_lineEquiv hE t
  have hA : Continuous A := continuous_const.add (b4cov_lineEquiv hE).continuous
  have hT := ((chartAt E x).continuousAt_symm hz).tendsto.comp (hA.continuousAt (x := z)).tendsto
  filter_upwards [hT.eventually hμ, hA.continuousAt.preimage_mem_nhds
    ((chartAt E x).open_target.mem_nhds hz)] with t ht htarg
  change (μ ((chartAt E x).symm (A t)) : ℂ) * _ = _
  dsimp only [Function.comp_def] at ht
  rw [ht, b4c_residue_chartFunction_coordinates hE x _ htarg]
  push_cast
  rfl

/-- The local density of the global cutoff derivative is the negative radial density.
Tag: RiemannRochRes. -/
theorem b4c_residue_chart_density [T2Space C]
    (hE : Module.finrank ℂ E = 1) (w : b4c_MeroForm E C hE)
    (μ : C → ℝ) (hμ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ μ)
    (hpoles : ∀ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 < 0 → μ =ᶠ[𝓝 x] 0)
    (x : C) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hball : ∀ z : ℂ, ‖z‖ ≤ b →
      chartAt E x x + b4cov_lineEquiv hE z ∈ (chartAt E x).target)
    (hG : ∀ z : ℂ, ‖z‖ < b → z ≠ 0 →
      AnalyticAt ℂ (HurwitzPrymRR_loc hE (b4c_residue_normalizedForm hE w) x) z)
    (hμgerm : ∀ y ∈ tsupport (b4c_residue_chartFunction hE x
        (fun t ↦ b4c_residue_profile a b ‖t‖)),
      μ =ᶠ[𝓝 y] fun q ↦ 1 - b4c_residue_chartFunction hE x
        (fun t ↦ b4c_residue_profile (a / 2) a ‖t‖) q)
    (P : ℂ →L[ℝ] ℝ) (z : ℂ) :
    b3Forms_chartFun (b4c_residue_basis hE) x
      (b3Forms_smulFun (b4c_residue_chartFunction hE x
        (fun t ↦ b4c_residue_profile a b ‖t‖))
        (b3Forms_d (b4c_residue_realForm hE
          (fun v ↦ (μ v.proj : ℂ) * b4c_residue_normalizedForm hE w v) P)))
      (chartAt E x x + b4cov_lineEquiv hE z) =
      P (-(((deriv (b4c_residue_profile (a / 2) a) ‖z‖ : ℝ) : ℂ) *
        (z * Complex.I / ‖z‖) *
        HurwitzPrymRR_loc hE (b4c_residue_normalizedForm hE w) x z)) := by
  have ha2 : 0 < a / 2 := by positivity
  have haa : a / 2 < a := by linarith
  let χ := b4c_residue_chartFunction hE x (fun t ↦ b4c_residue_profile a b ‖t‖)
  let A : ℂ → E := fun t ↦ chartAt E x x + b4cov_lineEquiv hE t
  let y := (chartAt E x).symm (A z)
  let θ := fun v : TangentBundle 𝓘(ℂ, E) C ↦
    (μ v.proj : ℂ) * b4c_residue_normalizedForm hE w v
  let G := HurwitzPrymRR_loc hE (b4c_residue_normalizedForm hE w) x
  have hθ : HurwitzPrymRR_IsLinear θ := by
    intro q c v v'
    change (μ q : ℂ) * b4c_residue_normalizedForm hE w ⟨q, c • v + v'⟩ = _
    rw [b4c_residue_normalizedForm_linear hE w q c v v']
    change (μ q : ℂ) * (c * _ + _) = c * ((μ q : ℂ) * _) + (μ q : ℂ) * _
    ring
  have hzero : a < ‖z‖ → deriv (b4c_residue_profile (a / 2) a) ‖z‖ = 0 := by
    intro hza
    exact b4c_residue_profile_deriv haa (fun h ↦ (not_le.mpr hza) h.2)
  by_cases ht : A z ∈ (chartAt E x).target
  · rw [b3Forms_chartFun, Set.indicator_of_mem ht, b3Forms_loc_smulFun]
    change χ y * b3Forms_loc (b3Forms_d (b4c_residue_realForm hE θ P)) x (A z)
      (b4c_residue_basis hE) = _
    have hχcoord : χ y = b4c_residue_profile a b ‖z‖ :=
      b4c_residue_chartFunction_coordinates hE x _ ht
    by_cases hχ : χ y = 0
    · have hza : a < ‖z‖ := by
        by_contra hn
        have hh := b4c_residue_profile_one hab (le_of_not_gt hn)
        rw [hh] at hχcoord
        exact zero_ne_one (hχ.symm.trans hχcoord)
      simp [hχ, hzero hza]
    · have hzb : ‖z‖ < b := by
        by_contra hn
        exact hχ (hχcoord.trans (b4c_residue_profile_zero hab (le_of_not_gt hn)))
      have he := b4c_residue_coefficient_germ hE w μ x (a / 2) a ht
        (hμgerm y (subset_tsupport _ hχ))
      have hrad := b4c_residue_radial_product (G := G) ha2 haa (hG z hzb)
      have hdiff : DifferentiableAt ℝ (HurwitzPrymRR_loc hE θ x) z :=
        hrad.1.congr_of_eventuallyEq he
      rw [b4c_residue_basis_coe, b4c_residue_loc_derivative hE θ hθ P
        (b4c_residue_cutoff_coefficient_smooth hE w μ hμ hpoles) x z ht hdiff,
        he.fderiv_eq, hrad.2]
      by_cases hza : ‖z‖ ≤ a
      · rw [hχcoord, b4c_residue_profile_one hab hza, one_mul]
      · simp [hzero (lt_of_not_ge hza)]
  · have hzb : b < ‖z‖ := by
      by_contra hn
      exact ht (hball z (le_of_not_gt hn))
    rw [b3Forms_chartFun, Set.indicator_of_notMem ht]
    simp [hzero (hab.trans hzb)]

end ResidueLocalAssembly

/-- A localized radial chart integral is the chosen real projection of the residue
contribution.
Tag: RiemannRochRes. -/
theorem b4c_residue_chartIntegral_eq
    [T2Space C] [MeasurableSpace E] [BorelSpace E]
    (hE : Module.finrank ℂ E = 1) (w : b4c_MeroForm E C hE)
    (μ : C → ℝ) (hμ : ContMDiff (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ ℝ) ∞ μ)
    (hpoles : ∀ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 < 0 → μ =ᶠ[nhds x] 0)
    (x : C) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hball : ∀ z : ℂ, ‖z‖ ≤ b →
      chartAt E x x + b4cov_lineEquiv hE z ∈ (chartAt E x).target)
    (hG : ∀ z : ℂ, ‖z‖ < b → z ≠ 0 →
      AnalyticAt ℂ (HurwitzPrymRR_loc hE (b4c_residue_normalizedForm hE w) x) z)
    (hμgerm : ∀ y ∈ tsupport (b4c_residue_chartFunction hE x
        (fun t ↦ b4c_residue_profile a b ‖t‖)),
      μ =ᶠ[nhds y] fun q ↦ 1 - b4c_residue_chartFunction hE x
        (fun t ↦ b4c_residue_profile (a / 2) a ‖t‖) q)
    (hlocal : (∫ z : ℂ,
      (((deriv (b4c_residue_profile (a / 2) a) ‖z‖ : ℝ) : ℂ) *
        (z * Complex.I / ‖z‖) *
        HurwitzPrymRR_loc hE (b4c_residue_normalizedForm hE w) x z)) =
          -(2 * (Real.pi : ℂ) * Complex.I * b4c_res (hE := hE) w x))
    (P : ℂ →L[ℝ] ℝ) :
    b3Forms_chartIntegral (b4c_residue_basis hE) x
      (b3Forms_smulFun (b4c_residue_chartFunction hE x
        (fun t ↦ b4c_residue_profile a b ‖t‖))
        (b3Forms_d (b4c_residue_realForm hE
          (fun v ↦ (μ v.proj : ℂ) * b4c_residue_normalizedForm hE w v) P))) =
      P (2 * (Real.pi : ℂ) * Complex.I * b4c_res (hE := hE) w x) := by
  have ha2 : 0 < a / 2 := by positivity
  have haa : a / 2 < a := by linarith
  have hInt := b4c_residue_density_integrable ha2 haa (fun z hz ↦
    hG z (hz.2.trans_lt hab) (norm_pos_iff.mp (ha2.trans_le hz.1)))
  have hIntNeg : Integrable (fun z : ℂ ↦
      -(((deriv (b4c_residue_profile (a / 2) a) ‖z‖ : ℝ) : ℂ) *
        (z * Complex.I / ‖z‖) *
        HurwitzPrymRR_loc hE (b4c_residue_normalizedForm hE w) x z)) := hInt.fun_neg
  rw [b4c_residue_chartIntegral_coordinates]
  simp_rw [b4c_residue_chart_density hE w μ hμ hpoles x ha hab hball hG hμgerm P]
  rw [P.integral_comp_comm hIntNeg]
  apply congrArg P
  have hneg : (∫ z : ℂ, -(((deriv (b4c_residue_profile (a / 2) a) ‖z‖ : ℝ) : ℂ) *
      (z * Complex.I / ‖z‖) *
      HurwitzPrymRR_loc hE (b4c_residue_normalizedForm hE w) x z)) =
      -(∫ z : ℂ, (((deriv (b4c_residue_profile (a / 2) a) ‖z‖ : ℝ) : ℂ) *
        (z * Complex.I / ‖z‖) *
        HurwitzPrymRR_loc hE (b4c_residue_normalizedForm hE w) x z)) := by
    simpa only using integral_neg (fun z : ℂ ↦
      (((deriv (b4c_residue_profile (a / 2) a) ‖z‖ : ℝ) : ℂ) *
        (z * Complex.I / ‖z‖) *
        HurwitzPrymRR_loc hE (b4c_residue_normalizedForm hE w) x z))
  rw [hneg, hlocal, neg_neg]

/-- Around each pole, one radius controls both punctured analyticity and every smaller
radial cutoff integral.
Tag: RiemannRochRes. -/
theorem b4c_residue_local_data (hE : Module.finrank ℂ E = 1)
    (w : b4c_MeroForm E C hE) (x : C) :
    ∃ r : ℝ, 0 < r ∧
      (∀ z : ℂ, ‖z‖ < r → z ≠ 0 →
        AnalyticAt ℂ (HurwitzPrymRR_loc hE (b4c_residue_normalizedForm hE w) x) z) ∧
      ∀ (a b : ℝ), 0 < a → a < b → b < r →
        (∫ z : ℂ,
          (Complex.I * fderiv ℝ
              (fun y : ℂ ↦ (b4c_residue_profile a b ‖y‖ : ℂ)) z 1 -
            fderiv ℝ
              (fun y : ℂ ↦ (b4c_residue_profile a b ‖y‖ : ℂ)) z Complex.I) *
            HurwitzPrymRR_loc hE (b4c_residue_normalizedForm hE w) x z) =
          -(2 * (Real.pi : ℂ) * Complex.I * b4c_res (hE := hE) w x) := by
  let G := HurwitzPrymRR_loc hE (b4c_residue_normalizedForm hE w) x
  have hmero : MeromorphicAt G 0 := (b4c_residue_normalizedForm_mem hE w).2 x
  have hA : ∀ᶠ z in nhds (0 : ℂ), z ≠ 0 → AnalyticAt ℂ G z := by
    simpa only [eventually_nhdsWithin_iff, mem_compl_singleton_iff] using
      hmero.eventually_analyticAt
  obtain ⟨rA, hrA, hA⟩ := Metric.eventually_nhds_iff.mp hA
  obtain ⟨rL, hrL, hL⟩ := b4c_residue_local_cutoff hmero
  refine ⟨min rA rL, lt_min hrA hrL, ?_, ?_⟩
  · intro z hz hne
    exact hA (by simpa only [dist_zero_right] using hz.trans_le (min_le_left rA rL)) hne
  · intro a b ha hab hbr
    rw [hL a b ha hab (hbr.trans_le (min_le_right rA rL))]
    exact congrArg Neg.neg (congrArg (fun q ↦ 2 * (Real.pi : ℂ) * Complex.I * q)
      (b4c_residue_normalizedForm_res hE w x))

theorem b4c_residue_sum_aux [T2Space C] [CompactSpace C] [ConnectedSpace C]
    (hE : Module.finrank ℂ E = 1) (w : b4c_MeroForm E C hE) :
    ∑ᶠ x : C, b4c_res (hE := hE) w x = 0 := by
  classical
  letI : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ hE
  letI : MeasurableSpace E := borel E
  haveI : BorelSpace E := ⟨rfl⟩
  let s := (b4c_residue_poles_finite hE w).toFinset
  choose R hR hA hlocal using fun x : C ↦ b4c_residue_local_data hE w x
  obtain ⟨a, b, hab, hχ, hχc, hχchart, hχone, hd, hball⟩ :=
    b4c_residue_radial_cutoffs hE (s : Set C) s.finite_toSet R hR
  let χ : C → C → ℝ := fun x ↦ b4c_residue_chartFunction hE x
    (fun z ↦ b4c_residue_profile (a x) (b x) ‖z‖)
  let ψ : C → C → ℝ := fun x ↦ b4c_residue_chartFunction hE x
    (fun z ↦ b4c_residue_profile (a x / 2) (a x) ‖z‖)
  let μ : C → ℝ := fun y ↦ 1 - ∑ i ∈ s, ψ i y
  have hψ : ∀ i ∈ s, ContMDiff (modelWithCornersSelf ℝ E)
      (modelWithCornersSelf ℝ ℝ) ∞ (ψ i) := by
    intro i hi
    apply b4c_residue_chartFunction_smooth hE i
    · exact b4c_residue_profile_radial_smooth (by positivity [ (hab i).1 ])
        (by linarith [(hab i).1])
    · exact b4c_residue_profile_radial_compact (by linarith [(hab i).1])
    · intro z hz
      apply hball i z
      have hzle : ‖z‖ ≤ a i := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using
          b4c_residue_profile_radial_support (by linarith [(hab i).1]) hz
      exact hzle.trans (hab i).2.1.le
  have hψone : ∀ i ∈ s, ψ i =ᶠ[nhds i] fun _ ↦ (1 : ℝ) := by
    intro i hi
    exact b4c_residue_chartFunction_one hE i _
      (b4c_residue_profile_radial_one (by positivity [ (hab i).1 ])
        (by linarith [(hab i).1]))
  have hone : ∀ i ∈ s, ∀ y ∈ tsupport (ψ i), χ i y = 1 := by
    intro i hi
    exact b4c_residue_nested_cutoffs hE i (hab i).1 (hab i).2.1 (hball i)
  have hsub : ∀ i ∈ s, tsupport (ψ i) ⊆ tsupport (χ i) := by
    intro i hi y hy
    exact subset_tsupport _ (by simp [hone i hi y hy])
  have hψd : (s : Set C).PairwiseDisjoint (fun i ↦ tsupport (ψ i)) := by
    intro i hi j hj hij
    exact (hd hi hj hij).mono (hsub i hi) (hsub j hj)
  have hμ : ContMDiff (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ ℝ) ∞ μ :=
    contMDiff_const.sub (ContMDiff.sum hψ)
  have hpoles : ∀ x, meromorphicOrderAt (HurwitzPrymRR_loc hE w x) 0 < 0 →
      μ =ᶠ[nhds x] 0 := by
    intro x hx
    apply b4c_residue_cutoff_vanishes s ψ hψone hψd
    exact (b4c_residue_poles_finite hE w).mem_toFinset.mpr hx
  have hproj (P : ℂ →L[ℝ] ℝ) :
      P (∑ i ∈ s, 2 * (Real.pi : ℂ) * Complex.I * b4c_res (hE := hE) w i) = 0 := by
    have hs := b4c_residue_stokes_localize hE w s χ ψ
      (fun i hi ↦ hχ i) hψ (fun i hi ↦ hχchart i) hd hone hpoles P
    have hterms : ∑ i ∈ s, b3Forms_chartIntegral (b4c_residue_basis hE) i
        (b3Forms_smulFun (χ i) (b3Forms_d (b4c_residue_realForm hE
          (fun v ↦ (μ v.proj : ℂ) * b4c_residue_normalizedForm hE w v) P))) =
        ∑ i ∈ s, P (2 * (Real.pi : ℂ) * Complex.I * b4c_res (hE := hE) w i) := by
      apply Finset.sum_congr rfl
      intro i hi
      have ha2 : 0 < a i / 2 := div_pos (hab i).1 (by norm_num)
      have haa : a i / 2 < a i := by linarith [(hab i).1]
      have haR : a i < R i := (hab i).2.1.trans (hab i).2.2
      have hLi := hlocal i (a i / 2) (a i) ha2 haa haR
      simp_rw [b4c_residue_profile_density ha2 haa] at hLi
      exact b4c_residue_chartIntegral_eq hE w μ hμ hpoles i
        (hab i).1 (hab i).2.1 (hball i)
        (fun z hz ↦ hA i z (hz.trans (hab i).2.2))
        (fun y hy ↦ b4c_residue_multiplier_germ s χ ψ hd hone hi hy) hLi P
    rw [hterms] at hs
    simpa only [map_sum] using hs
  let Z : ℂ := ∑ i ∈ s, 2 * (Real.pi : ℂ) * Complex.I * b4c_res (hE := hE) w i
  have hZ : Z = 0 := by
    apply Complex.ext
    · exact hproj Complex.reCLM
    · exact hproj Complex.imCLM
  have hsum : ∑ i ∈ s, b4c_res (hE := hE) w i = 0 := by
    have hfactor : Z = (2 * (Real.pi : ℂ) * Complex.I) *
        ∑ i ∈ s, b4c_res (hE := hE) w i := by
      simp only [Z, Finset.mul_sum]
    rw [hfactor] at hZ
    exact (mul_eq_zero.mp hZ).resolve_left (by norm_num [Real.pi_ne_zero])
  rw [b4c_residue_finsum_eq_poles_sum hE w, hsum]
/-- RiemannRochTop: a continuously differentiable curve misses a point of a complex surface. -/
lemma RiemannRochTop_smooth_curve_omits [Nonempty C] (hE : Module.finrank ℂ E = 1)
    (γ : ℝ → C) (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ) :
    ∃ p : C, ∀ t, γ t ≠ p := by
  have : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ hE
  let x : C := Classical.choice inferInstance
  let e := chartAt E x
  obtain ⟨v, hv, hmiss, -, -⟩ := b3Rest_exists_generic hE hγ x 0 0
    e.open_target ⟨e x, e.map_source (mem_chart_source E x)⟩
  refine ⟨e.symm v, fun t ht ↦ hmiss ?_⟩
  exact ⟨t, ht ▸ e.map_target hv, by rw [ht]; exact e.right_inv hv⟩

/-- RiemannRochTop: a sphere homeomorphism taking a chosen point to infinity. -/
lemma RiemannRochTop_move_puncture (p : OnePoint ℂ) :
    ∃ e : OnePoint ℂ ≃ₜ OnePoint ℂ, e p = OnePoint.infty := by
  induction p using OnePoint.rec with
  | infty => exact ⟨Homeomorph.refl _, rfl⟩
  | coe z =>
    refine ⟨((Homeomorph.addRight (-z)).onePointCongr).trans b4cov_sphInvHomeo, ?_⟩
    change b4cov_sphInv (OnePoint.map (Homeomorph.addRight (-z)) (z : OnePoint ℂ)) = _
    simp

/-- RiemannRochTop: inversion is holomorphic on the sphere, including zero and infinity. -/
lemma RiemannRochTop_sphere_inversion_holomorphic :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω b4cov_sphInv := by
  have h0 : b4cov_chart0 ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ω (OnePoint ℂ) :=
    IsManifold.chart_mem_maximalAtlas ((0 : ℂ) : OnePoint ℂ)
  have hI : b4cov_chartInf ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ω (OnePoint ℂ) :=
    IsManifold.chart_mem_maximalAtlas (OnePoint.infty : OnePoint ℂ)
  have hIT : b4cov_chartInf.target = Set.univ := by
    simp [b4cov_chartInf, b4cov_chart0_target]
  intro p
  induction p using OnePoint.rec with
  | coe z =>
    have hz : (z : OnePoint ℂ) ∈ b4cov_chart0.source := by
      rw [b4cov_chart0_source]; exact Set.mem_range_self z
    have hd := (contMDiffAt_symm_of_mem_maximalAtlas hI
      (show b4cov_chart0 (z : OnePoint ℂ) ∈ b4cov_chartInf.target by rw [hIT]; trivial)).comp
        (z : OnePoint ℂ) (contMDiffAt_of_mem_maximalAtlas h0 hz)
    apply hd.congr_of_eventuallyEq
    filter_upwards [b4cov_chart0.open_source.mem_nhds hz] with y hy
    rw [b4cov_chart0_source] at hy
    obtain ⟨w, rfl⟩ := hy
    simp only [Function.comp_apply, b4cov_chart0_coe, b4cov_chartInf_symm]
  | infty =>
    have hz : (OnePoint.infty : OnePoint ℂ) ∈ b4cov_chartInf.source :=
      mem_chart_source ℂ OnePoint.infty
    have hd := (contMDiffAt_symm_of_mem_maximalAtlas h0
      (show b4cov_chartInf OnePoint.infty ∈ b4cov_chart0.target by
        rw [b4cov_chart0_target]; trivial)).comp
          OnePoint.infty (contMDiffAt_of_mem_maximalAtlas hI hz)
    apply hd.congr_of_eventuallyEq
    filter_upwards [b4cov_chartInf.open_source.mem_nhds hz] with y hy
    change y ∈ Set.univ ∩ b4cov_sphInv ⁻¹' b4cov_chart0.source at hy
    change b4cov_sphInv y = b4cov_chart0.symm (b4cov_chart0 (b4cov_sphInv y))
    exact (b4cov_chart0.left_inv hy.2).symm

/-- RiemannRochTop: affine translations extend holomorphically across the point at infinity. -/
lemma RiemannRochTop_sphere_translation_holomorphic (a : ℂ) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (Homeomorph.addRight a).onePointCongr := by
  let T := (Homeomorph.addRight a).onePointCongr
  have h0 : b4cov_chart0 ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) ω (OnePoint ℂ) :=
    IsManifold.chart_mem_maximalAtlas ((0 : ℂ) : OnePoint ℂ)
  intro p
  induction p using OnePoint.rec with
  | coe z =>
    have hz : (z : OnePoint ℂ) ∈ b4cov_chart0.source := by
      rw [b4cov_chart0_source]; exact Set.mem_range_self z
    have hd := (b4cov_coe_contMDiff.contMDiffAt (x := b4cov_chart0 (z : OnePoint ℂ) + a)).comp
      (z : OnePoint ℂ) ((contMDiffAt_of_mem_maximalAtlas h0 hz).add contMDiffAt_const)
    apply hd.congr_of_eventuallyEq
    filter_upwards [b4cov_chart0.open_source.mem_nhds hz] with y hy
    rw [b4cov_chart0_source] at hy
    obtain ⟨w, rfl⟩ := hy
    change ((w + a : ℂ) : OnePoint ℂ) = ((b4cov_chart0 (w : OnePoint ℂ) + a : ℂ) : OnePoint ℂ)
    rw [b4cov_chart0_coe]
  | infty =>
    have hq : ContDiffAt ℂ ω (fun z : ℂ ↦ z / (1 + a * z)) 0 :=
      contDiffAt_id.div (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)) (by simp)
    have heq : (b4cov_chartInf ∘ T ∘ b4cov_chartInf.symm) =ᶠ[𝓝 (0 : ℂ)]
        (fun z : ℂ ↦ z / (1 + a * z)) := by
      have hne : ∀ᶠ z : ℂ in 𝓝 0, 1 + a * z ≠ 0 :=
        (by fun_prop : Continuous (fun z : ℂ ↦ 1 + a * z)).continuousAt.preimage_mem_nhds
          (isOpen_ne.mem_nhds (by simp))
      filter_upwards [hne] with z hz
      by_cases hz0 : z = 0
      · subst z
        simp [Function.comp_def, b4cov_chartInf_symm, b4cov_chartInf_apply,
          b4cov_sphInv_zero, T, b4cov_chart0_coe]
      · have hza : z⁻¹ + a ≠ 0 := by
          intro h
          apply hz
          calc
            1 + a * z = (z⁻¹ + a) * z := by rw [add_mul, inv_mul_cancel₀ hz0]
            _ = 0 := by rw [h, zero_mul]
        simp only [Function.comp_apply, b4cov_chartInf_symm, b4cov_sphInv_coe hz0]
        change b4cov_chartInf ((z⁻¹ + a : ℂ) : OnePoint ℂ) = _
        rw [b4cov_chartInf_apply, b4cov_sphInv_coe hza, b4cov_chart0_coe]
        field_simp
    have hd := hq.congr_of_eventuallyEq heq
    rw [contMDiffAt_iff]
    refine ⟨T.continuous.continuousAt, ?_⟩
    change ContDiffWithinAt ℂ ω
      (extChartAt 𝓘(ℂ, ℂ) (OnePoint.infty : OnePoint ℂ) ∘ T ∘
        (extChartAt 𝓘(ℂ, ℂ) (OnePoint.infty : OnePoint ℂ)).symm)
      (Set.range (𝓘(ℂ, ℂ))) (extChartAt 𝓘(ℂ, ℂ) (OnePoint.infty : OnePoint ℂ) OnePoint.infty)
    simpa only [extChartAt, b4cov_chartAt_infty, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id, id_eq,
      b4cov_chartInf_apply, b4cov_sphInv_infty, b4cov_chart0_coe] using hd.contDiffWithinAt

/-- RiemannRochTop: any chosen sphere puncture can be moved to infinity biholomorphically. -/
lemma RiemannRochTop_move_puncture_biholomorphic (p : OnePoint ℂ) :
    ∃ e : OnePoint ℂ ≃ₜ OnePoint ℂ, e p = OnePoint.infty ∧
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e ∧ ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e.symm := by
  induction p using OnePoint.rec with
  | infty => exact ⟨Homeomorph.refl _, rfl, contMDiff_id, contMDiff_id⟩
  | coe z =>
    let T := (Homeomorph.addRight (-z)).onePointCongr
    have hT : T.symm = (Homeomorph.addRight z).onePointCongr := by
      apply Homeomorph.ext
      intro p
      induction p using OnePoint.rec with
      | infty => rfl
      | coe w =>
        change ((w - -z : ℂ) : OnePoint ℂ) = ((w + z : ℂ) : OnePoint ℂ)
        simp
    refine ⟨T.trans b4cov_sphInvHomeo, ?_, ?_, ?_⟩
    · change b4cov_sphInv (OnePoint.map (Homeomorph.addRight (-z)) (z : OnePoint ℂ)) = _
      simp
    · exact RiemannRochTop_sphere_inversion_holomorphic.comp
        (RiemannRochTop_sphere_translation_holomorphic (-z))
    · change ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (T.symm ∘ b4cov_sphInv)
      rw [hT]
      exact (RiemannRochTop_sphere_translation_holomorphic z).comp
        RiemannRochTop_sphere_inversion_holomorphic

/-- RiemannRochTop: translated inverse coordinates give normalized holomorphic charts at infinity. -/
lemma RiemannRochTop_inverse_affine_chart (a : ℂ) :
    ∃ e : OpenPartialHomeomorph (OnePoint ℂ) ℂ,
      (OnePoint.infty : OnePoint ℂ) ∈ e.source ∧ e OnePoint.infty = 0 ∧
      e.target = Set.univ ∧ e.symm 0 = OnePoint.infty ∧
      (∀ z : ℂ, z ≠ 0 → e.symm z = ((a + z⁻¹ : ℂ) : OnePoint ℂ)) ∧
      ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e OnePoint.infty := by
  let T := (Homeomorph.addRight (-a)).onePointCongr
  let e := T.toOpenPartialHomeomorph.trans b4cov_chartInf
  have hmem : (OnePoint.infty : OnePoint ℂ) ∈ b4cov_chartInf.source :=
    mem_chart_source ℂ OnePoint.infty
  refine ⟨e, ⟨Set.mem_univ _, hmem⟩, ?_, ?_, ?_, ?_, ?_⟩
  · change b4cov_chartInf OnePoint.infty = 0
    rw [b4cov_chartInf_apply, b4cov_sphInv_infty, b4cov_chart0_coe]
  · simp [e, b4cov_chartInf, b4cov_chart0_target]
  · change T.symm (b4cov_chartInf.symm 0) = _
    rw [b4cov_chartInf_symm, b4cov_sphInv_zero]
    rfl
  · intro z hz
    change T.symm (b4cov_chartInf.symm z) = _
    rw [b4cov_chartInf_symm, b4cov_sphInv_coe hz]
    change ((z⁻¹ - -a : ℂ) : OnePoint ℂ) = ((a + z⁻¹ : ℂ) : OnePoint ℂ)
    simp [add_comm]
  · have hI := contMDiffAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, ℂ)) (n := ω) (OnePoint.infty : OnePoint ℂ)) hmem
    change ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (b4cov_chartInf ∘ T) OnePoint.infty
    have ht : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω T OnePoint.infty :=
      (RiemannRochTop_sphere_translation_holomorphic (-a)).contMDiffAt
    exact hI.comp OnePoint.infty ht

end HodgeLean.Foundations.Program
