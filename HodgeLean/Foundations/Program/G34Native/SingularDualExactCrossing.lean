module

public import HodgeLean.Foundations.Program.G34Native.SingularDualCohomology
public import HodgeLean.Foundations.Program.G34Native.SmoothCapRepresentatives

@[expose] public section

/-! # The crossing identity for an exact integral cochain -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Program.G34Native

/-- An exact cochain has zero cap class and zero cycle evaluation, so its
dual representative has zero transverse intersection with every loop.
Source: Hatcher, Algebraic Topology, §3.3, cap product on cohomology. -/
theorem singular_dual_crossing_of_exact_cochain
    {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T]
    [ConnectedSpace T] [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ, ℂ) ω T]
    (c : LinearMap.ker ((SingularChainComplex ℤ (TopCat.of T)).sc 2).g.hom)
    (φ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of T)) 1)
    (hφ : φ.comp (Simplicial.boundary ℤ 1) = 0)
    (η : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of T)) 0)
    (hη : φ = Simplicial.coboundary ℤ 0 η)
    (γ δ : b3_SmoothLoop ℂ T)
    (hγ : b6m_loopClass T γ =
      ((SingularChainComplex ℤ (TopCat.of T)).sc 1).moduleCatHomologyClass
        (singularDualCycle φ hφ c))
    (htr : b3_Transverse ℂ γ δ) :
    b3_intersection ℂ γ δ = -φ (smoothLoopSingularCycle δ).1 := by
  have hz : ((SingularChainComplex ℤ (TopCat.of T)).sc 1).moduleCatHomologyClass
      (singularDualCycle φ hφ c) = 0 := by
    rw [← capHomologyMap_eq_singularDualCycle]
    subst φ
    rw [Simplicial.capHomologyMap_coboundary]
    rfl
  obtain ⟨P, -, hP⟩ := b6m_period_lattice_map_exists T
  let Q := b3Rest2_QZ (E := ℂ) (C := T) (by simp) (b3Rest2_key (by simp))
  have hQ : b3_IsIntersectionForm ℂ Q := b3Rest2_isIntersectionForm _ _
  have hi : b3_intersection ℂ γ δ = 0 := by
    rw [← hQ γ δ htr, ← hP γ, hγ, hz, map_zero, map_zero, LinearMap.zero_apply]
  have he : φ (smoothLoopSingularCycle δ).1 = 0 := by
    exact cochain_eval_eq_of_sub_eq_coboundary φ 0 η
      (by rw [sub_zero, hη]) (smoothLoopSingularCycle δ)
  rw [hi, he, neg_zero]

end HodgeLean.Foundations.Program.G34Native
