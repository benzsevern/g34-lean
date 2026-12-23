module

public import HodgeLean.Foundations.Program.G34Native.CircleWindingSupport
public import HodgeLean.Foundations.Program.G34Native.IntegralPrimitiveCircleMap

@[expose] public section

/-! # The winding cocycle is supported on its actual regular-level fibre -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Program.G34Native

/-- The real-primitive winding cocycle vanishes on every singular chain in
the complement of the specified level.
Source: Hatcher, Algebraic Topology, §§1.3, 3.1, relative circle cochains. -/
theorem integralPrimitiveWinding_level_complement
    {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
    [IsManifold 𝓘(ℂ, ℂ) ω T] [ConnectedSpace T]
    (θ : b3_HolForm ℂ T)
    (hint : ∀ γ : b3_SmoothLoop ℂ T, ∃ m : ℤ, (b3_period ℂ T γ θ).re = m)
    (p₀ : T) (cut : ℝ) :
    (circleWindingCocycle (integralPrimitiveCircleMap θ hint p₀) cut).1.comp
      (hg8_chainMap
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(b3Unimod_L θ p₀ cut)ᶜ, T)) 1) = 0 := by
  apply circleWindingCocycle_pullback_zero
  intro a ha
  apply a.property
  have hm : (a : T) ∈
      (integralPrimitiveCircleMap θ hint p₀) ⁻¹' {(cut : UnitAddCircle)} := ha
  rw [integralPrimitiveCircleMap_fibre θ hint p₀ cut] at hm
  exact hm

end HodgeLean.Foundations.Program.G34Native
