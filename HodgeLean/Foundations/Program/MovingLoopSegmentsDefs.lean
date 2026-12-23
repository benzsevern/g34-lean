module
-- shake: keep-all

public import HodgeLean.Foundations.Program.HolomorphicRelativeFramesDefs
public import HodgeLean.Foundations.Program.HurwitzFamilyMarkedB62cLoopRepresentatives
public import HodgeLean.Foundations.Program.CurveJacobianAPathInt

/-! Moving polygonal representatives for periods in fibred charts.
Implication from the holomorphic family atlas to a local chart-segment representation. -/

@[expose] public section

noncomputable section
open scoped Manifold ContDiff
open HodgeLean.Foundations.Library.Families.HolomorphicCurveFamily
open HodgeLean.Foundations.Program.HolomorphicRelativeFrames

namespace HodgeLean.Foundations.Program.MovingLoopSegments

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B X : Type} [TopologicalSpace B] [TopologicalSpace X] {β : B → E} {π : X → B}
    {C : B → Type} [∀ b, TopologicalSpace (C b)] [∀ b, ChartedSpace ℂ (C b)]
    [∀ b, IsManifold 𝓘(ℂ, ℂ) ω (C b)]
    {e : ∀ b, C b ≃ₜ {x // π x = b}}

/-- A moving loop presented as a finite family of reparametrized chart segments.
Source: the product-total chart cover and floor loop of `PrymVariationFramesCover` and
`PrymVariationFramesMoving` (checked against source). -/
structure Polygon (A : HolomorphicFamilyAtlas E β π C e) (U : Set B) {b₀ : B}
    (γ : b3_SmoothLoop ℂ (C b₀)) where
  N : Set B
  open_N : IsOpen N
  centre_mem : b₀ ∈ N
  subset_U : N ⊆ U
  loops : ∀ b, b3_SmoothLoop ℂ (C b)
  central_class : b6m_loopClass (C b₀) (loops b₀) = b6m_loopClass (C b₀) γ
  continuous_loops : ContinuousOn (fun p : B × ℝ ↦ (e p.1 ((loops p.1).val p.2)).val)
    (N ×ˢ Set.univ)
  count : ℕ
  chart : Fin count → OpenPartialHomeomorph X (E × ℂ)
  chart_mem : ∀ i, chart i ∈ A.chart.atlas
  start : Fin count → ℂ
  finish : Fin count → E → ℂ
  analytic_finish : ∀ i, AnalyticAt ℂ (finish i) (β b₀)
  segment_target : ∀ b ∈ N, ∀ i, ∀ s ∈ Set.Icc (0 : ℝ) 1,
    (β b, start i + (s : ℂ) * (finish i (β b) - start i)) ∈ (chart i).target
  paths : ∀ b, Fin count → ℝ → C b
  path_eq : ∀ b ∈ N, ∀ i t, (e b (paths b i t)).val =
    (chart i).symm (β b, start i + (b3A_step t : ℂ) * (finish i (β b) - start i))
  sum_paths : ∀ b ∈ N, ∀ form : b3_HolForm ℂ (C b),
    b3_period ℂ (C b) (loops b) form = ∑ i, b3_pathIntegral ℂ (C b) (paths b i) form

example (A : HolomorphicFamilyAtlas E β π C e) {U : Set B} {b₀ : B}
    {γ : b3_SmoothLoop ℂ (C b₀)} (P : Polygon A U γ) : b₀ ∈ P.N :=
  P.centre_mem

/-- Coefficient of the relative form on a segment times the oriented displacement.
Source: `b66m_moving_period_integrals` (checked against source). -/
def integrand (a : E × ℂ → ℂ) (z : ℂ) (w : E → ℂ) (q : E × ℂ) : ℂ :=
  a (q.1, z + q.2 * (w q.1 - z)) * (w q.1 - z)

example (a : E × ℂ → ℂ) (z : ℂ) (q : E × ℂ) :
    integrand a z (fun _ ↦ z) q = 0 := by
  simp [integrand]

end HodgeLean.Foundations.Program.MovingLoopSegments
