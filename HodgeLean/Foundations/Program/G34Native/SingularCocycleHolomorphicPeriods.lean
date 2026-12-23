module

public import HodgeLean.Foundations.Program.G34Native.SingularSmoothPeriodExactness

@[expose] public section

/-! # Integral cocycle evaluations as real holomorphic periods -/
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Program.G34Native

/-- An integral one-cocycle on a compact connected complex curve has the
real periods of a holomorphic form, with its original integer normalization.
Source: Farkas–Kra, Riemann Surfaces, 2nd ed., GTM 71, Ch. III;
Hatcher, Algebraic Topology, §3.1, evaluation on integral one-homology. -/
theorem singular_cocycle_holomorphic_real_periods
    {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T]
    [ConnectedSpace T] [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ, ℂ) ω T]
    (φ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of T)) 1)
    (hφ : φ.comp (Simplicial.boundary ℤ 1) = 0) :
    ∃ θ : b3_HolForm ℂ T, ∀ γ : b3_SmoothLoop ℂ T,
      (b3_period ℂ T γ θ).re = (φ (smoothLoopSingularCycle γ).1 : ℝ) := by
  obtain ⟨l, hl⟩ := b6m_descIntegralCocycle ℤ
    ((SingularChainComplex ℤ (TopCat.of T)).sc 1) ℤ φ (by
      change φ.comp ((SingularChainComplex ℤ (TopCat.of T)).d
        ((ComplexShape.down ℕ).prev 1) 1).hom = 0
      rw [ChainComplex.prev ℕ 1]
      exact hφ)
  obtain ⟨P, hP⟩ := b6m_period_evaluation_exists T
  let f : b6m_H1 T →ₗ[ℤ] ℚ := (Int.castAddHom ℚ).toIntLinearMap.comp l
  obtain ⟨θ, hθ⟩ := b6m_rational_functional_period T P hP f
  refine ⟨θ, fun γ ↦ ?_⟩
  have he := hθ (b6m_loopClass T γ)
  rw [hP γ] at he
  have hlγ : l (b6m_loopClass T γ) = φ (smoothLoopSingularCycle γ).1 :=
    hl (smoothLoopSingularCycle γ)
  change ((l (b6m_loopClass T γ) : ℚ) : ℝ) = (b3_period ℂ T γ θ).re at he
  rw [hlγ] at he
  simpa only [Rat.cast_intCast] using he.symm

/-- A non-exact integral cocycle has a nonzero holomorphic real-period
representative. Its periods retain the original integer values.
Source: Farkas–Kra, Riemann Surfaces, 2nd ed., GTM 71, Ch. III;
Hatcher, Algebraic Topology, §3.1. -/
theorem singular_cocycle_nonzero_holomorphic_real_periods
    {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T]
    [ConnectedSpace T] [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ, ℂ) ω T]
    (φ : Simplicial.Cochain ℤ (TopCat.toSSet.obj (TopCat.of T)) 1)
    (hφ : φ.comp (Simplicial.boundary ℤ 1) = 0)
    (hne : ¬ ∃ η, φ = Simplicial.coboundary ℤ 0 η) :
    ∃ θ : b3_HolForm ℂ T, θ ≠ 0 ∧ ∀ γ : b3_SmoothLoop ℂ T,
      (b3_period ℂ T γ θ).re = (φ (smoothLoopSingularCycle γ).1 : ℝ) := by
  obtain ⟨θ, hθ⟩ := singular_cocycle_holomorphic_real_periods φ hφ
  refine ⟨θ, ?_, hθ⟩
  intro hzero
  apply hne
  apply singular_cocycle_exact_of_smooth_loop_eval_zero φ hφ
  intro γ
  have hp : b3_period ℂ T γ (0 : b3_HolForm ℂ T) = 0 :=
    b3Forms_linearDual_apply_zero (b3Forms_period_mem_linearDual γ)
  have he := hθ γ
  rw [hzero, hp, Complex.zero_re] at he
  exact_mod_cast he.symm

end HodgeLean.Foundations.Program.G34Native
