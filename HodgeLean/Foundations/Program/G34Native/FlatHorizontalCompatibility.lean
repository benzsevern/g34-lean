module

public import HodgeLean.Foundations.Program.CurveJacobianUnimodTraj

@[expose] public section

/-! # Compatibility of horizontal shifts in overlapping flat charts -/
set_option maxHeartbeats 400000
noncomputable section
open Set Filter Manifold
open scoped Topology ContDiff
namespace HodgeLean.Foundations.Program.G34Native

/-- Horizontal shifts from the same point agree throughout any common
coordinate radius, even when the two flat-chart sources differ.
Source: Forster, Lectures on Riemann Surfaces, §§19–21, translation charts
of a nonvanishing holomorphic differential. -/
theorem flat_horizontal_chart_independent
    {T : Type} [TopologicalSpace T] [T2Space T] [ChartedSpace ℂ T]
    [IsManifold 𝓘(ℂ, ℂ) ω T] {θ : b3_HolForm ℂ T}
    (Fl Fl' : b3Unimod_Flat (by simp) θ) {y : T}
    (hy : y ∈ Fl.F.source) (hy' : y ∈ Fl'.F.source)
    {R : ℝ} (hR : 0 < R)
    (hball : Metric.ball (Fl.F y) R ⊆ Fl.F.target)
    (hball' : Metric.ball (Fl'.F y) R ⊆ Fl'.F.target)
    {s : ℝ} (hs : |s| < R) :
    Fl.F.symm (Fl.F y + (s : ℂ)) = Fl'.F.symm (Fl'.F y + (s : ℂ)) := by
  apply Fl.symm_eq_symm Fl' hball hball'
    (by rw [Fl.F.left_inv hy, Fl'.F.left_inv hy']) (s : ℂ)
  simpa [Metric.mem_ball, dist_eq_norm, Complex.norm_real, Real.norm_eq_abs] using hs

end HodgeLean.Foundations.Program.G34Native
