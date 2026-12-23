module

public import HodgeLean.Foundations.Program.G34Native.SmoothIntersectionRepresentatives
public import HodgeLean.Foundations.Program.G34Native.SmoothCocyclePeriods

@[expose] public section

/-! # Transverse loop cycles retaining integral cocycle evaluation -/

set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Program.G34Native

/-- The actual singular cycle of a smooth periodic loop. -/
def smoothLoopSingularCycle
    {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
    [IsManifold 𝓘(ℂ, ℂ) ω T] (γ : b3_SmoothLoop ℂ T) :
    LinearMap.ker ((SingularChainComplex ℤ (TopCat.of T)).sc 1).g.hom :=
  HodgeLean.Adapters.loopCycle ℤ
    ⟨γ.2.1.lift, by
      rw [← QuotientAddGroup.isOpenQuotientMap_mk.continuous_comp_iff]
      exact γ.2.2.continuous⟩

/-- The cycle uses precisely the homology convention of the retained marking. -/
theorem smoothLoopSingularCycle_class
    {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
    [IsManifold 𝓘(ℂ, ℂ) ω T] (γ : b3_SmoothLoop ℂ T) :
    ((SingularChainComplex ℤ (TopCat.of T)).sc 1).moduleCatHomologyClass
      (smoothLoopSingularCycle γ) = b6m_loopClass T γ := rfl

/-- A marked pairing against an arbitrary integral cycle can be computed on
transverse loops while retaining evaluation of a specified integral cocycle. -/
theorem transverse_pairing_representatives_with_evaluation
    {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T]
    [ConnectedSpace T] [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ, ℂ) ω T]
    (P : b6m_H1 T →ₗ[ℤ] b3_periodLattice ℂ T)
    (hP : ∀ γ : b3_SmoothLoop ℂ T,
      P (b6m_loopClass T γ) = b3_latticePeriod ℂ T γ)
    (Q : LinearMap.BilinForm ℤ (b3_periodLattice ℂ T))
    (hQ : b3_IsIntersectionForm ℂ Q)
    (φ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of T)) 1)
    (hφ : φ.comp (Simplicial.boundary ℤ 1) = 0)
    (a : b6m_H1 T)
    (z : LinearMap.ker ((SingularChainComplex ℤ (TopCat.of T)).sc 1).g.hom) :
    ∃ γ δ : b3_SmoothLoop ℂ T,
      b6m_loopClass T γ = a ∧ b3_Transverse ℂ γ δ ∧
      φ (smoothLoopSingularCycle δ).1 = φ z.1 ∧
      Q (P a)
        (P (((SingularChainComplex ℤ (TopCat.of T)).sc 1).moduleCatHomologyClass z)) =
          b3_intersection ℂ γ δ := by
  obtain ⟨γ, δ, hγ, htr, hδ, hQδ⟩ :=
    period_pairing_eq_transverse_intersection P hP Q hQ a
      (((SingularChainComplex ℤ (TopCat.of T)).sc 1).moduleCatHomologyClass z)
  refine ⟨γ, δ, hγ, htr, ?_, hQδ⟩
  apply cocycle_eval_eq_of_period_eq P hP φ hφ
  rw [smoothLoopSingularCycle_class, hP δ, hδ]

end HodgeLean.Foundations.Program.G34Native
