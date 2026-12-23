module

public import HodgeLean.Foundations.Program.G34Native.SingularDualRepresentative
public import HodgeLean.Foundations.Program.G34Native.SingularDualFaceOrientation
public import HodgeLean.Foundations.Program.G34Native.SmoothCapRepresentatives
public import HodgeLean.Foundations.Program.G34Native.SingularCocycleChartCover
public import HodgeLean.Foundations.Program.G34Native.SingularDualExactCrossing
public import HodgeLean.Foundations.Program.G34Native.SingularCocycleHolomorphicPeriods
public import HodgeLean.Foundations.Program.G34Native.IntegralPrimitiveWindingComparison
public import HodgeLean.Foundations.Program.G34Native.RegularLevelIntersection
public import HodgeLean.Foundations.Program.G34Native.RegularLevelWindingCap

@[expose] public section

/-! # Smooth crossing counts for an explicit singular dual-spoke cycle -/
set_option maxHeartbeats 400000
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Program.G34Native

/-- The dual-spoke cycle of a complex-oriented fundamental cycle evaluates a
one-cocycle by negative transverse intersection. The representative is the
explicit linear combination of barycentric spokes, with alternating face weights.
Source: Hatcher, Algebraic Topology, §3.3; Bott–Tu, Differential Forms in
Algebraic Topology, §§5–6; Griffiths–Harris, Principles of Algebraic
Geometry, §0.4. -/
theorem singular_dual_transverse_crossing_aux
    {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T]
    [ConnectedSpace T] [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ, ℂ) ω T]
    (c : LinearMap.ker ((SingularChainComplex ℤ (TopCat.of T)).sc 2).g.hom)
    (hc : ∀ x : T,
      (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom
          (((SingularChainComplex ℤ (TopCat.of T)).sc 2).moduleCatHomologyClass c) =
        b6m_surfaceLocalClass ℤ x)
    (φ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of T)) 1)
    (hφ : φ.comp (Simplicial.boundary ℤ 1) = 0)
    (γ δ : b3_SmoothLoop ℂ T)
    (hγ : b6m_loopClass T γ =
      ((SingularChainComplex ℤ (TopCat.of T)).sc 1).moduleCatHomologyClass
        (singularDualCycle φ hφ c))
    (htr : b3_Transverse ℂ γ δ) :
    b3_intersection ℂ γ δ = -φ (smoothLoopSingularCycle δ).1 := by
  classical
  by_cases hexact : ∃ η, φ = Simplicial.coboundary ℤ 0 η
  · obtain ⟨η, hη⟩ := hexact
    exact singular_dual_crossing_of_exact_cochain c φ hφ η hη γ δ hγ htr
  · obtain ⟨θ, hθ0, hθ⟩ := singular_cocycle_nonzero_holomorphic_real_periods φ hφ hexact
    have hint : ∀ ε : b3_SmoothLoop ℂ T, ∃ m : ℤ, (b3_period ℂ T ε θ).re = m :=
      fun ε ↦ ⟨φ (smoothLoopSingularCycle ε).1, hθ ε⟩
    let p₀ := γ.1 0
    obtain ⟨R, hR⟩ := regularLevelComponents_transverse_exists θ hθ0 hint p₀ {δ}
    let κ := circleWindingCocycle (integralPrimitiveCircleMap θ hint p₀) R.value
    have hk : κ.1.comp (Simplicial.boundary ℤ 1) = 0 := κ.2
    obtain ⟨η, hη⟩ := integralPrimitiveWinding_comparison φ hφ θ hint hθ p₀ R.value
    have he := singularDualCycle_class_eq_of_sub_eq_coboundary φ κ.1 hφ hk η hη c
    have hcap := regularLevel_winding_cap_aux θ hint p₀ R
      (((SingularChainComplex ℤ (TopCat.of T)).sc 2).moduleCatHomologyClass c) hc
    have hclass : b6m_loopClass T γ = -∑ i, b6m_loopClass T (R.loop i) :=
      hγ.trans (he.trans ((capHomologyMap_eq_singularDualCycle κ.1 hk c).symm.trans hcap))
    obtain ⟨htrans, hsum⟩ := regularLevel_intersection_sum θ hint p₀ R δ
      (hR δ (by simp))
    have hsumZ : ∑ i, b3_intersection ℂ (R.loop i) δ =
        φ (smoothLoopSingularCycle δ).1 := by
      apply Int.cast_injective (α := ℝ)
      exact hsum.trans (hθ δ)
    obtain ⟨P, -, hP⟩ := b6m_period_lattice_map_exists T
    let Q := b3Rest2_QZ (E := ℂ) (C := T) (by simp) (b3Rest2_key (by simp))
    have hQ : b3_IsIntersectionForm ℂ Q := b3Rest2_isIntersectionForm _ _
    rw [← hQ γ δ htr, ← hP γ, hclass]
    have hpair : Q (P (-∑ i, b6m_loopClass T (R.loop i)))
        (b3_latticePeriod ℂ T δ) = -∑ i, b3_intersection ℂ (R.loop i) δ := by
      simp only [map_neg, map_sum, LinearMap.neg_apply, LinearMap.sum_apply, hP]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      exact hQ (R.loop i) δ (htrans i)
    rw [hpair, hsumZ]

end HodgeLean.Foundations.Program.G34Native
