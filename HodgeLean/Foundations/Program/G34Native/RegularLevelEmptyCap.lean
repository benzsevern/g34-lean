module

public import HodgeLean.Foundations.Program.G34Native.IntegralPrimitiveWindingSupport
public import HodgeLean.Foundations.Program.G34Native.RegularLevelLoops

@[expose] public section

/-! # Vanishing of the winding cocycle when the retained fibre is empty -/
set_option maxHeartbeats 400000
noncomputable section
open Set Filter Manifold CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
open scoped Topology ContDiff
namespace HodgeLean.Foundations.Program.G34Native

/-- With no retained components the selected level is empty, so its actual
winding cocycle is zero on all ambient chains.
Source: Hatcher, Algebraic Topology, §§1.3, 3.1, relative circle cochains. -/
theorem regularLevel_winding_zero_of_count_zero
    {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
    [IsManifold 𝓘(ℂ, ℂ) ω T] [ConnectedSpace T]
    {θ : b3_HolForm ℂ T} {p₀ : T} (R : RegularLevelComponents θ p₀)
    (hint : ∀ γ : b3_SmoothLoop ℂ T, ∃ m : ℤ, (b3_period ℂ T γ θ).re = m)
    (hcount : R.count = 0) :
    (circleWindingCocycle (integralPrimitiveCircleMap θ hint p₀) R.value).1 = 0 := by
  have havoid : ∀ y : T, integralPrimitiveCircleMap θ hint p₀ y ≠
      (R.value : UnitAddCircle) := by
    intro y hy
    have hm : y ∈ (integralPrimitiveCircleMap θ hint p₀) ⁻¹' {(R.value : UnitAddCircle)} := hy
    rw [integralPrimitiveCircleMap_fibre, ← R.cover] at hm
    obtain ⟨i, hi⟩ := mem_iUnion.mp hm
    have hi' := i.isLt
    omega
  apply b6m_chainMap_ext _ 1 ℤ
  intro σ
  change (circleWindingCocycle (integralPrimitiveCircleMap θ hint p₀) R.value).1
    (Simplicial.chainOfSimplex ℤ σ) = 0
  rw [circleWindingCocycle_apply]
  apply circleWindingValue_zero_of_avoids
  intro s
  exact havoid _

end HodgeLean.Foundations.Program.G34Native
