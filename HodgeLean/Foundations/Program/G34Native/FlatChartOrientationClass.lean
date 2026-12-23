module

public import HodgeLean.Foundations.Program.G34Native.FlatChartLocalOrientation

@[expose] public section

/-! # Flat-coordinate local generators equal the complex surface generators -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Manifold CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
open scoped Topology ContDiff
namespace HodgeLean.Foundations.Program.G34Native

/-- Every retained flat coordinate gives the specified complex local generator.
Source: Forster, Lectures on Riemann Surfaces, §§19–21; Hatcher, §3.3. -/
theorem flatChart_localClass_surface
    {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ, ℂ) ω T]
    {θ : b3_HolForm ℂ T} (Fl : b3Unimod_Flat (by simp) θ)
    (y : T) (hy : y ∈ Fl.F.source) :
    b6m_localClassOfChart ℤ 1 (hga_complexCoordinateChart Fl.F) y
        (by simpa only [hga_complexCoordinateChart_source] using hy) =
      b6m_surfaceLocalClass ℤ y := by
  obtain ⟨ρ, hρ, hd⟩ := flatChart_inverse_chart_deriv Fl (Fl.F y) (Fl.F.map_source hy)
  exact (hga_scalarChart_localClass_eq ℤ Fl.F (chartAt ℂ Fl.q) y hy (Fl.source_sub hy)
    ρ hρ hd).trans
    (hga_atlas_localClass_surface ℤ (chartAt ℂ Fl.q) (chart_mem_atlas ℂ Fl.q) y
      (Fl.source_sub hy))

end HodgeLean.Foundations.Program.G34Native
