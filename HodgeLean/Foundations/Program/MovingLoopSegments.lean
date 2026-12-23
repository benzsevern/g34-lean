module
-- shake: keep-all

public import HodgeLean.Foundations.Program.MovingLoopSegmentsProofs

/-! Moving polygonal representatives for periods in fibred charts.
Implication from the holomorphic family atlas to a local chart-segment representation. -/

public section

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

/-- The original central loop has a moving polygonal representative in fibred charts.
Source: `b63e_exists_chartCover`, `b63e_floorLoop_pathIntegral`, and
`PrymVariationFramesMoving` (checked against source). -/
theorem exists_polygon [FiniteDimensional ℂ E] [∀ b, ConnectedSpace (C b)]
    (A : HolomorphicFamilyAtlas E β π C e) (hβ : Topology.IsOpenEmbedding β)
    {U : Set B} (hU : IsOpen U) {b₀ : B} (hb₀ : b₀ ∈ U)
    (γ : b3_SmoothLoop ℂ (C b₀)) :
    Nonempty (Polygon A U γ) :=
  exists_polygon_aux A hβ hU hb₀ γ

/-- The product of the chart coefficient and oriented displacement is jointly analytic
at each point of the central parameter interval.
Source: `relForm`, `AnalyticAt.comp`, and `AnalyticAt.mul`. -/
theorem integrand_analytic {A : HolomorphicFamilyAtlas E β π C e} (hβ : Topology.IsOpenEmbedding β)
    {U : Set B} (hU : IsOpen U) {b₀ : B} {γ : b3_SmoothLoop ℂ (C b₀)}
    (P : Polygon A U γ) (i : Fin P.count) (a : E × ℂ → ℂ)
    (ha : AnalyticOn ℂ a ((P.chart i).target ∩ Prod.fst ⁻¹' (β '' U))) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1,
      AnalyticAt ℂ (integrand a (P.start i) (P.finish i)) (β b₀, (s : ℂ)) :=
  integrand_analytic_aux hβ hU P i a ha

/-- Changing variables removes the endpoint-flattening reparametrization from the period.
Source: `b3A_integral_reparam` and the segment calculation in `PrymVariationFramesSlice`
(checked against source). -/
theorem segment_period {A : HolomorphicFamilyAtlas E β π C e} (hβ : Topology.IsOpenEmbedding β)
    {U : Set B} (hU : IsOpen U) {b₀ : B} {γ : b3_SmoothLoop ℂ (C b₀)}
    (P : Polygon A U γ) (θ : relForm A U) (i : Fin P.count) (a : E × ℂ → ℂ)
    (ha : AnalyticOn ℂ a ((P.chart i).target ∩ Prod.fst ⁻¹' (β '' U)))
    (hθ : ∀ b ∈ U, ∀ x : C b, (e b x).val ∈ (P.chart i).source →
      ∀ v : TangentSpace 𝓘(ℂ, ℂ) x, θ.val b ⟨x, v⟩ = a (P.chart i (e b x).val) *
        (show ℂ from mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
          (fun y : C b ↦ (P.chart i (e b y).val).2) x v)) :
    ∀ b ∈ P.N, b3_pathIntegral ℂ (C b) (P.paths b i) (θ.val b) =
      ∫ t in (0 : ℝ)..1, integrand a (P.start i) (P.finish i) (β b, (t : ℂ)) :=
  segment_period_aux hβ hU P θ i a ha hθ

example [FiniteDimensional ℂ E] [∀ b, ConnectedSpace (C b)]
    (A : HolomorphicFamilyAtlas E β π C e) (hβ : Topology.IsOpenEmbedding β)
    {U : Set B} (hU : IsOpen U) {b₀ : B} (hb₀ : b₀ ∈ U)
    (γ : b3_SmoothLoop ℂ (C b₀)) :
    ∃ Γ : ∀ b, b3_SmoothLoop ℂ (C b),
      b6m_loopClass (C b₀) (Γ b₀) = b6m_loopClass (C b₀) γ := by
  obtain ⟨P⟩ := exists_polygon A hβ hU hb₀ γ
  exact ⟨P.loops, P.central_class⟩

#print axioms exists_polygon
#print axioms integrand_analytic
#print axioms segment_period

end HodgeLean.Foundations.Program.MovingLoopSegments
