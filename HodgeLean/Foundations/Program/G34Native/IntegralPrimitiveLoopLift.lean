module

public import HodgeLean.Foundations.Program.G34Native.IntegralPrimitiveCircleMap
public import HodgeLean.Foundations.Program.CurveJacobianUnimodMain

@[expose] public section

/-! # Actual real lifts of circle primitives along smooth loops -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Manifold
open scoped Topology ContDiff
namespace HodgeLean.Foundations.Program.G34Native

variable {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
  [IsManifold 𝓘(ℂ, ℂ) ω T] [ConnectedSpace T]

/-- Integrating from the initial point supplies a continuous real lift along
an actual smooth loop.
Source: Forster, Lectures on Riemann Surfaces, §§19–21; path primitives. -/
def integralPrimitiveLoopLift (θ : b3_HolForm ℂ T) (p₀ : T)
    (γ : b3_SmoothLoop ℂ T) : C(unitInterval, ℝ) :=
  ⟨fun t ↦ b3Unimod_f θ p₀ (γ.1 0) +
      (∫ s in (0 : ℝ)..(t : ℝ), b3Unimod_X θ γ s).re, by
    apply continuous_const.add
    exact (continuous_iff_continuousAt.mpr fun t ↦
      (b3Unimod_hasDerivAt_lift θ γ t).continuousAt).comp continuous_subtype_val⟩

/-- The integrated real path projects to the specified circle primitive at
every parameter, retaining the chosen base point. -/
theorem integralPrimitiveLoopLift_projection (θ : b3_HolForm ℂ T)
    (hint : ∀ γ : b3_SmoothLoop ℂ T, ∃ m : ℤ, (b3_period ℂ T γ θ).re = m)
    (p₀ : T) (γ : b3_SmoothLoop ℂ T) (t : unitInterval) :
    ((integralPrimitiveLoopLift θ p₀ γ t : ℝ) : UnitAddCircle) =
      integralPrimitiveCircleMap θ hint p₀ (γ.1 t) := by
  obtain ⟨m, hm⟩ := b3Unimod_f_path hint p₀ γ.2.2 0 t
  change ((b3Unimod_f θ p₀ (γ.1 0) +
      (∫ s in (0 : ℝ)..(t : ℝ), b3Unimod_X θ γ s).re : ℝ) : UnitAddCircle) =
    (b3Unimod_f θ p₀ (γ.1 t) : UnitAddCircle)
  have he : b3Unimod_f θ p₀ (γ.1 t) =
      b3Unimod_f θ p₀ (γ.1 0) +
        (∫ s in (0 : ℝ)..(t : ℝ), b3Unimod_X θ γ s).re + m := by
    change b3Unimod_f θ p₀ (γ.1 t) - b3Unimod_f θ p₀ (γ.1 0) =
      (∫ s in (0 : ℝ)..(t : ℝ), b3Unimod_X θ γ s).re + m at hm
    linarith
  rw [he, unitAddCircle_coe_add_int]

end HodgeLean.Foundations.Program.G34Native
