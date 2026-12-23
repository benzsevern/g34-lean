module

public import HodgeLean.Foundations.Program.G34Native.IntegralPrimitiveLoopLift
public import HodgeLean.Foundations.Program.G34Native.CircleWindingPaths
public import HodgeLean.Foundations.Program.G34Native.SmoothCapRepresentatives

@[expose] public section

/-! # Integer winding evaluations retain the real holomorphic periods -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
open HodgeLean.Adapters
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Program.G34Native

/-- The winding cocycle of the real primitive evaluates on the actual smooth
loop cycle as the real period, with no change of integer normalization.
Source: Forster, Lectures on Riemann Surfaces, §§19–21;
Hatcher, Algebraic Topology, §1.3, winding through covering lifts. -/
theorem integralPrimitiveWinding_smoothLoop
    {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
    [IsManifold 𝓘(ℂ, ℂ) ω T] [ConnectedSpace T]
    (θ : b3_HolForm ℂ T)
    (hint : ∀ γ : b3_SmoothLoop ℂ T, ∃ m : ℤ, (b3_period ℂ T γ θ).re = m)
    (p₀ : T) (cut : ℝ) (γ : b3_SmoothLoop ℂ T) :
    ((circleWindingCocycle (integralPrimitiveCircleMap θ hint p₀) cut).1
      (smoothLoopSingularCycle γ).1 : ℝ) = (b3_period ℂ T γ θ).re := by
  let p : C(UnitAddCircle, T) :=
    ⟨γ.2.1.lift, by
      rw [← QuotientAddGroup.isOpenQuotientMap_mk.continuous_comp_iff]
      exact γ.2.2.continuous⟩
  have hp (t : ℝ) : p (t : UnitAddCircle) = γ.1 t := rfl
  have he := circleWindingCocycle_loop
    (integralPrimitiveCircleMap θ hint p₀) cut p (integralPrimitiveLoopLift θ p₀ γ)
    (fun t ↦ by
      rw [hp]
      exact integralPrimitiveLoopLift_projection θ hint p₀ γ t)
  change ((circleWindingCocycle (integralPrimitiveCircleMap θ hint p₀) cut).1
    (loopCycle ℤ p).1 : ℝ) = _
  rw [he]
  simp [integralPrimitiveLoopLift, b3_period, b3_pathPeriod, b3_pathIntegral, b3Unimod_X]

end HodgeLean.Foundations.Program.G34Native
