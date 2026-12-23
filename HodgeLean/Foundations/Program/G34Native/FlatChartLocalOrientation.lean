module

public import HodgeLean.Foundations.Program.CurveJacobianUnimodFlat
public import HodgeLean.Foundations.Program.PrymParabolicIntersectionLocalDegree

@[expose] public section

/-! # Complex local orientation of retained flat charts -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Manifold CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
open scoped Topology ContDiff
namespace HodgeLean.Foundations.Program.G34Native
variable {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
  [IsManifold 𝓘(ℂ, ℂ) ω T] {θ : b3_HolForm ℂ T}

/-- The inverse flat coordinate has nonzero complex derivative in its
retained ambient chart. The path identity `dF = θ` rules out a zero derivative.
Source: Forster, Lectures on Riemann Surfaces, §§19–21, flat coordinates. -/
theorem flatChart_inverse_chart_deriv (Fl : b3Unimod_Flat (by simp) θ)
    (z : ℂ) (hz : z ∈ Fl.F.target) :
    ∃ ρ : ℂ, ρ ≠ 0 ∧
      HasDerivAt (fun w : ℂ ↦ chartAt ℂ Fl.q (Fl.F.symm w)) ρ z := by
  have hy : Fl.F.symm z ∈ Fl.F.source := Fl.F.map_target hz
  have hys : Fl.F.symm z ∈ (chartAt ℂ Fl.q).source := Fl.source_sub hy
  have hchart : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (chartAt ℂ Fl.q) (Fl.F.symm z) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas Fl.q) hys
  have hg : DifferentiableAt ℂ (fun w ↦ chartAt ℂ Fl.q (Fl.F.symm w)) z :=
    (hchart.comp z (Fl.smooth z hz)).contDiffAt.differentiableAt (by norm_num)
  let ρ := deriv (fun w ↦ chartAt ℂ Fl.q (Fl.F.symm w)) z
  refine ⟨ρ, ?_, hg.hasDerivAt⟩
  let ℓ : ℝ → ℂ := fun t ↦ z + (t : ℂ)
  let γ : ℝ → T := fun t ↦ Fl.F.symm (ℓ t)
  have hℓ : ContDiffAt ℝ 1 ℓ 0 :=
    (contDiff_const.add Complex.ofRealCLM.contDiff).contDiffAt
  have hℓd : HasDerivAt ℓ (1 : ℂ) (0 : ℝ) := by
    simpa [ℓ] using (Complex.ofRealCLM.hasFDerivAt (x := (0 : ℝ))).hasDerivAt.const_add z
  have hγ : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 γ 0 :=
    Fl.contMDiffAt_symm_comp hℓ (by simpa only [ℓ, Complex.ofReal_zero, add_zero] using hz)
  have hγ0 : γ 0 = Fl.F.symm z := by simp [γ, ℓ]
  have hγsrc : γ 0 ∈ Fl.F.source := by rw [hγ0]; exact hy
  have hfd := Fl.hasDeriv γ 0 hγ hγsrc
  have hback : HasDerivAt (fun t : ℝ ↦ Fl.F (γ t)) 1 0 := by
    apply hℓd.congr_of_eventuallyEq
    have hcont : Tendsto ℓ (𝓝 0) (𝓝 z) := by
      simpa only [ℓ, Complex.ofReal_zero, add_zero] using hℓ.continuousAt.tendsto
    have htarget : ∀ᶠ w : ℂ in 𝓝 z, w ∈ Fl.F.target := Fl.F.open_target.mem_nhds hz
    have ht := hcont.eventually htarget
    filter_upwards [ht] with t ht
    exact Fl.F.right_inv ht
  have hv : θ.1 ⟨γ 0, b3_velocity ℂ T γ 0⟩ = 1 := hfd.unique hback
  have hh : HasFDerivAt (fun w ↦ chartAt ℂ Fl.q (Fl.F.symm w))
      ((ContinuousLinearMap.toSpanSingleton ℂ ρ).restrictScalars ℝ) (ℓ 0) := by
    simpa only [ℓ, Complex.ofReal_zero, add_zero] using
      hg.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hd := hh.comp_hasDerivAt (0 : ℝ) hℓd
  have hreal : HasDerivAt (chartAt ℂ Fl.q ∘ γ) ρ 0 := by
    simpa [γ, ℓ, ρ, Function.comp_def] using hd
  have hint := b3Unimod_integrand_chart θ.2 (ContinuousLinearMap.id ℂ ℂ) (1 : ℂ)
    (by intro w; simp) γ Fl.q 0 hγ (by rw [hγ0]; exact hys)
  rw [hreal.deriv] at hint
  change θ.1 ⟨γ 0, b3_velocity ℂ T γ 0⟩ = ρ * b3A_coef θ.1 Fl.q 1 (γ 0) at hint
  intro hρ
  rw [hρ, zero_mul, hv] at hint
  exact one_ne_zero hint

end HodgeLean.Foundations.Program.G34Native
