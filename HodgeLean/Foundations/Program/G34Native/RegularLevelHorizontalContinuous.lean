module

public import HodgeLean.Foundations.Program.G34Native.RegularLevelHorizontalLocal

@[expose] public section

/-! # Continuous horizontal strips along the retained level -/
set_option maxHeartbeats 400000
noncomputable section
open Set Filter Manifold
open scoped Topology ContDiff
namespace HodgeLean.Foundations.Program.G34Native

/-- Horizontal displacement is jointly continuous throughout the retained
half-radius strip, although its definition selects charts independently.
Source: Forster, Lectures on Riemann Surfaces, §§19–21, translation charts. -/
theorem regularLevel_horizontalShift_continuous
    {T : Type} [TopologicalSpace T] [T2Space T] [ChartedSpace ℂ T]
    [IsManifold 𝓘(ℂ, ℂ) ω T] [ConnectedSpace T]
    {θ : b3_HolForm ℂ T} {p₀ : T} (R : RegularLevelComponents θ p₀) :
    Continuous (fun a : ↥(Ioo (-(R.radius / 2)) (R.radius / 2)) ×
      ↥(b3Unimod_L θ p₀ R.value) ↦ R.horizontalShift a.1 a.2) := by
  rw [continuous_iff_continuousAt]
  intro a
  let Fl := R.horizontalChart a.2
  obtain ⟨hsrc, hball⟩ := regularLevel_horizontalChart_spec R a.2
  have hyc : ContinuousAt (fun b : ↥(Ioo (-(R.radius / 2)) (R.radius / 2)) ×
      ↥(b3Unimod_L θ p₀ R.value) ↦ (b.2 : T)) a :=
    (continuous_subtype_val.comp continuous_snd).continuousAt
  have hFc : ContinuousAt (fun b : ↥(Ioo (-(R.radius / 2)) (R.radius / 2)) ×
      ↥(b3Unimod_L θ p₀ R.value) ↦ Fl.F b.2) a :=
    ContinuousAt.comp (f := fun b : ↥(Ioo (-(R.radius / 2)) (R.radius / 2)) ×
      ↥(b3Unimod_L θ p₀ R.value) ↦ (b.2 : T)) (Fl.F.continuousAt hsrc) hyc
  have hc : ContinuousAt (fun b : ↥(Ioo (-(R.radius / 2)) (R.radius / 2)) ×
      ↥(b3Unimod_L θ p₀ R.value) ↦ Fl.F b.2 + ((b.1 : ℝ) : ℂ)) a :=
    hFc.add (Complex.continuous_ofReal.comp
      (continuous_subtype_val.comp continuous_fst)).continuousAt
  have ht : Fl.F a.2 + ((a.1 : ℝ) : ℂ) ∈ Fl.F.target := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_eq_abs]
    have hx := abs_lt.mpr a.1.property
    linarith [R.radius_pos]
  have he : (fun b : ↥(Ioo (-(R.radius / 2)) (R.radius / 2)) ×
      ↥(b3Unimod_L θ p₀ R.value) ↦ R.horizontalShift b.1 b.2) =ᶠ[𝓝 a]
      (fun b ↦ Fl.F.symm (Fl.F b.2 + ((b.1 : ℝ) : ℂ))) := by
    have hs := hyc.eventually (Fl.F.open_source.mem_nhds hsrc)
    have hn := hFc.eventually (Metric.ball_mem_nhds (Fl.F a.2)
      (by linarith [R.radius_pos] : 0 < R.radius / 2))
    filter_upwards [hs, hn] with b hb hn
    exact regularLevel_horizontalShift_fixed_chart R Fl a.2 hball b.2 hb hn
      (abs_lt.mpr b.1.property)
  exact ContinuousAt.congr
    (ContinuousAt.comp (f := fun b : ↥(Ioo (-(R.radius / 2)) (R.radius / 2)) ×
      ↥(b3Unimod_L θ p₀ R.value) ↦ Fl.F b.2 + ((b.1 : ℝ) : ℂ))
      (Fl.F.continuousAt_symm ht) hc) he.symm

end HodgeLean.Foundations.Program.G34Native
