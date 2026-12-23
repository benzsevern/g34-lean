module

public import HodgeLean.Foundations.Program.G34Native.RegularLevelHorizontalShift

@[expose] public section

/-! # Fixed-chart expressions for horizontal displacements of a level -/
set_option maxHeartbeats 400000
noncomputable section
open Set Filter Manifold
open scoped Topology ContDiff
namespace HodgeLean.Foundations.Program.G34Native

/-- Nearby level points can be displaced in a single fixed flat chart,
regardless of their independently selected horizontal charts.
Source: Forster, Lectures on Riemann Surfaces, §§19–21, translation charts. -/
theorem regularLevel_horizontalShift_fixed_chart
    {T : Type} [TopologicalSpace T] [T2Space T] [ChartedSpace ℂ T]
    [IsManifold 𝓘(ℂ, ℂ) ω T] [ConnectedSpace T]
    {θ : b3_HolForm ℂ T} {p₀ : T} (R : RegularLevelComponents θ p₀)
    (Fl : b3Unimod_Flat (by simp) θ) (q : T)
    (hball : Metric.ball (Fl.F q) R.radius ⊆ Fl.F.target)
    (y : b3Unimod_L θ p₀ R.value) (hy : (y : T) ∈ Fl.F.source)
    (hnear : dist (Fl.F y) (Fl.F q) < R.radius / 2)
    {x : ℝ} (hx : |x| < R.radius / 2) :
    R.horizontalShift x y = Fl.F.symm (Fl.F y + (x : ℂ)) := by
  have hb : Metric.ball (Fl.F y) (R.radius / 2) ⊆ Fl.F.target := by
    intro z hz
    apply hball
    have ht := dist_triangle z (Fl.F y) (Fl.F q)
    rw [Metric.mem_ball] at hz ⊢
    linarith
  obtain ⟨hy', hb'⟩ := regularLevel_horizontalChart_spec R y
  exact flat_horizontal_chart_independent (R.horizontalChart y) Fl hy' hy
    (by linarith [R.radius_pos] : 0 < R.radius / 2)
    ((Metric.ball_subset_ball (by linarith [R.radius_pos])).trans hb') hb hx

end HodgeLean.Foundations.Program.G34Native
