module

public import HodgeLean.Foundations.Program.G34Native.SingularCocycleExactness
public import HodgeLean.Foundations.Program.G34Native.SmoothCapRepresentatives

@[expose] public section

/-! # Exactness detected by smooth loop evaluations -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Program.G34Native

/-- On a compact connected complex curve, an integral cocycle with zero
evaluation on every smooth loop has an actual integral primitive.
Source: Hatcher, Algebraic Topology, §3.1; smooth representatives of integral one-homology. -/
theorem singular_cocycle_exact_of_smooth_loop_eval_zero
    {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T]
    [ConnectedSpace T] [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ, ℂ) ω T]
    (φ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of T)) 1)
    (hφ : φ.comp (Simplicial.boundary ℤ 1) = 0)
    (hz : ∀ γ : b3_SmoothLoop ℂ T, φ (smoothLoopSingularCycle γ).1 = 0) :
    ∃ η : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of T)) 0,
      φ = Simplicial.coboundary ℤ 0 η := by
  letI : LocallyPathConnectedSpace T := ChartedSpace.locallyPathConnectedSpace ℂ T
  letI : PathConnectedSpace T := PathConnectedSpace.of_locallyPathConnectedSpace
  obtain ⟨l, hl⟩ := b6m_descIntegralCocycle ℤ
    ((SingularChainComplex ℤ (TopCat.of T)).sc 1) ℤ φ (by
      change φ.comp ((SingularChainComplex ℤ (TopCat.of T)).d
        ((ComplexShape.down ℕ).prev 1) 1).hom = 0
      rw [ChainComplex.prev ℕ 1]
      exact hφ)
  apply singular_cochain_exact_of_cycle_eval_zero φ
  intro z
  obtain ⟨γ, hγ⟩ := b6m_smooth_loopClass_surjective T
    (((SingularChainComplex ℤ (TopCat.of T)).sc 1).moduleCatHomologyClass z)
  have hval : l (b6m_loopClass T γ) = 0 := (hl (smoothLoopSingularCycle γ)).trans (hz γ)
  rw [hγ] at hval
  exact (hl z).symm.trans hval

end HodgeLean.Foundations.Program.G34Native
