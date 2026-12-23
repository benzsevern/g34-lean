module

public import HodgeLean.RealDefs.Port.AlgebraicTopology.LocalHomology.ChartFundamentalClassInvariance
public import HodgeLean.RealDefs.Port.AlgebraicTopology.LocalHomology.ChartFundamentalClassGenerator
public import HodgeLean.Adapters.NormalConeB4aClassManifoldInverse

@[expose] public section

/-! # Local orientation comparison on complex manifolds -/
noncomputable section
open AlgebraicTopology.Singular HodgeLean.Adapters
open scoped Manifold ContDiff
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000

/-- Analytic charts on the same complex manifold give equal local classes. -/
theorem analytic_manifold_localClassOfChart_eq
    {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [T1Space M]
    [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ω M]
    (d : ℕ) (e e' : OpenPartialHomeomorph M (Fin d → ℂ))
    (he : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, Fin d → ℂ) ω e e.source)
    (he' : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, Fin d → ℂ) ω e' e'.source)
    (x : M) (hx : x ∈ e.source) (hx' : x ∈ e'.source) :
    localClassOfChart d e x hx = localClassOfChart d e' x hx' := by
  have hei := a3b4a_classManifoldChart_inverse e he
  have hei' := a3b4a_classManifoldChart_inverse e' he'
  apply localClassOfChart_eq_of_analyticAt_transition
  · have hi := (hei (e x) (e.map_source hx)).contMDiffAt
      (e.open_target.mem_nhds (e.map_source hx))
    have hf : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Fin d → ℂ) ω e' (e.symm (e x)) := by
      rw [e.left_inv hx]
      exact (he' x hx').contMDiffAt (e'.open_source.mem_nhds hx')
    exact (hf.comp _ hi).contDiffAt.analyticAt
  · have hi := (hei' (e' x) (e'.map_source hx')).contMDiffAt
      (e'.open_target.mem_nhds (e'.map_source hx'))
    have hf : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Fin d → ℂ) ω e (e'.symm (e' x)) := by
      rw [e'.left_inv hx']
      exact (he x hx).contMDiffAt (e.open_source.mem_nhds hx)
    exact (hf.comp _ hi).contDiffAt.analyticAt

/-- Doubling a chart class changes its exact normalization. -/
theorem localClassOfChart_scale_mutation
    {M : Type} [TopologicalSpace M] [T1Space M]
    (d : ℕ) (e : OpenPartialHomeomorph M (Fin d → ℂ))
    (x : M) (hx : x ∈ e.source) :
    (2 : ℚ) • localClassOfChart d e x hx ≠ localClassOfChart d e x hx := by
  intro h
  have hz : (2 - 1 : ℚ) • localClassOfChart d e x hx = 0 := by
    rw [sub_smul, one_smul, h, sub_self]
  have hz' : localClassOfChart d e x hx = 0 := by
    simpa only [show (2 - 1 : ℚ) = 1 by norm_num, one_smul] using hz
  exact localClassOfChart_ne_zero d e x hx hz'

end HodgeLean.Foundations.Motives
