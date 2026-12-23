module

public import HodgeLean.Foundations.Program.G34Native.IntegralPrimitiveWindingPeriods
public import HodgeLean.Foundations.Program.G34Native.SingularSmoothPeriodExactness

@[expose] public section

/-! # Integral comparison with the winding cocycle of a real primitive -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Program.G34Native

/-- Matching real holomorphic periods identify an integral cocycle with the
winding cocycle up to an actual integral coboundary.
Source: Hatcher, Algebraic Topology, §3.1, integral cohomology in degree one;
Forster, Lectures on Riemann Surfaces, §§19–21. -/
theorem integralPrimitiveWinding_comparison
    {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T]
    [ConnectedSpace T] [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ, ℂ) ω T]
    (φ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of T)) 1)
    (hφ : φ.comp (Simplicial.boundary ℤ 1) = 0)
    (θ : b3_HolForm ℂ T)
    (hint : ∀ γ : b3_SmoothLoop ℂ T, ∃ m : ℤ, (b3_period ℂ T γ θ).re = m)
    (hθ : ∀ γ : b3_SmoothLoop ℂ T,
      (b3_period ℂ T γ θ).re = (φ (smoothLoopSingularCycle γ).1 : ℝ))
    (p₀ : T) (cut : ℝ) :
    ∃ η : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of T)) 0,
      φ - (circleWindingCocycle (integralPrimitiveCircleMap θ hint p₀) cut).1 =
        Simplicial.coboundary ℤ 0 η := by
  let κ := circleWindingCocycle (integralPrimitiveCircleMap θ hint p₀) cut
  apply singular_cocycle_exact_of_smooth_loop_eval_zero (φ - κ.1)
  · have hk : κ.1.comp (Simplicial.boundary ℤ 1) = 0 := κ.2
    rw [LinearMap.sub_comp, hφ, hk, sub_self]
  · intro γ
    change φ (smoothLoopSingularCycle γ).1 - κ.1 (smoothLoopSingularCycle γ).1 = 0
    apply sub_eq_zero.mpr
    apply Int.cast_injective (α := ℝ)
    exact (hθ γ).symm.trans (integralPrimitiveWinding_smoothLoop θ hint p₀ cut γ).symm

end HodgeLean.Foundations.Program.G34Native
