module

public import HodgeLean.Foundations.Program.G34Native.SingularRelativeCocycleDescent
public import HodgeLean.Foundations.Program.G34Native.IntegralPrimitiveWindingSupport

@[expose] public section

/-! # The actual relative winding cocycle supported on the retained level -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Manifold CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
open scoped Topology ContDiff
namespace HodgeLean.Foundations.Program.G34Native

/-- The winding cochain is the exact pullback of a cocycle on the actual
relative complex for the complement of its specified level.
Source: Hatcher, Algebraic Topology, §§3.1, 3.3, supported cochains and cap. -/
theorem regularLevel_relative_winding_cocycle
    {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
    [IsManifold 𝓘(ℂ, ℂ) ω T] [ConnectedSpace T]
    {θ : b3_HolForm ℂ T} {p₀ : T} (R : RegularLevelComponents θ p₀)
    (hint : ∀ γ : b3_SmoothLoop ℂ T, ∃ m : ℤ, (b3_period ℂ T γ θ).re = m) :
    ∃ ψ : RelativeCocycle ℤ
        (TopPair.ofSubset (X := TopCat.of T) (b3Unimod_L θ p₀ R.value)ᶜ) 1,
      relativeCochainToAbsolute ℤ
          (TopPair.ofSubset (X := TopCat.of T) (b3Unimod_L θ p₀ R.value)ᶜ) 1 ψ.1 =
        (circleWindingCocycle (integralPrimitiveCircleMap θ hint p₀) R.value).1 := by
  apply singular_relative_cocycle_of_vanishing
  · exact (circleWindingCocycle (integralPrimitiveCircleMap θ hint p₀) R.value).2
  · exact integralPrimitiveWinding_level_complement θ hint p₀ R.value

end HodgeLean.Foundations.Program.G34Native
