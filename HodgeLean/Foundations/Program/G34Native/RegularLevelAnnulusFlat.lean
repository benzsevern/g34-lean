module

public import HodgeLean.Foundations.Program.G34Native.RegularLevelAnnulus

@[expose] public section

/-! # Flat coordinate formulas retaining the orientation of actual annuli -/
set_option maxHeartbeats 400000
noncomputable section
open Set Filter Manifold
open scoped Topology ContDiff
namespace HodgeLean.Foundations.Program.G34Native

/-- Near each periodic parameter the annulus has the exact flat formula
`F(Γ(t₀)) + x - i P (t - t₀)`, uniformly over its compact normal interval.
Source: Forster, Lectures on Riemann Surfaces, §§19–21, translation charts. -/
theorem regularLevel_annulus_flat_formula
    {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T]
    [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ, ℂ) ω T] [ConnectedSpace T]
    {θ : b3_HolForm ℂ T} {p₀ : T} (R : RegularLevelComponents θ p₀)
    (hint : ∀ γ : b3_SmoothLoop ℂ T, ∃ m : ℤ, (b3_period ℂ T γ θ).re = m)
    (i : Fin R.count) (t₀ : ℝ) :
    let Fl := R.horizontalChart (R.levelCircle i (t₀ : UnitAddCircle))
    ∀ᶠ t in 𝓝 t₀, ∀ x : ↥(Icc (-(R.radius / 4)) (R.radius / 4)),
      R.annulus hint i (x, ((t : ℝ) : UnitAddCircle)) =
        Fl.F.symm (Fl.F (R.curve i (R.period i * t₀)) + ((x : ℝ) : ℂ) -
          Complex.I * (R.period i : ℂ) * ((t - t₀ : ℝ) : ℂ)) := by
  let Fl := R.horizontalChart (R.levelCircle i (t₀ : UnitAddCircle))
  obtain ⟨hsrc, hball⟩ := regularLevel_horizontalChart_spec R
    (R.levelCircle i (t₀ : UnitAddCircle))
  have hsrc' : R.curve i (R.period i * t₀) ∈ Fl.F.source := hsrc
  have hp : Continuous (fun t : ℝ ↦ R.period i * t) := continuous_const.mul continuous_id
  have hev := hp.continuousAt.eventually ((R.vertical i).eventually Fl hsrc')
  have hc : ContinuousAt (fun t : ℝ ↦ Fl.F (R.curve i (R.period i * t))) t₀ :=
    ContinuousAt.comp (f := fun t : ℝ ↦ R.curve i (R.period i * t))
      (Fl.F.continuousAt hsrc')
      (((R.vertical i).continuous.comp hp).continuousAt)
  have hn := hc.eventually (Metric.ball_mem_nhds
    (Fl.F (R.curve i (R.period i * t₀)))
    (by linarith [R.radius_pos] : 0 < R.radius / 2))
  filter_upwards [hev, hn] with t ⟨ht, hcoord⟩ hnear
  intro x
  have hx : |(x : ℝ)| < R.radius / 2 := by
    have hx' := abs_le.mpr x.property
    linarith [R.radius_pos]
  have he := regularLevel_horizontalShift_fixed_chart R Fl
    (R.curve i (R.period i * t₀)) hball
    (R.levelCircle i (t : UnitAddCircle)) ht hnear hx
  change R.horizontalShift x (R.levelCircle i (t : UnitAddCircle)) = _
  rw [he]
  change Fl.F.symm (Fl.F (R.curve i (R.period i * t)) + ((x : ℝ) : ℂ)) = _
  rw [hcoord]
  congr 1
  push_cast
  ring

end HodgeLean.Foundations.Program.G34Native
