module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Families.SubmersionLift
public import HodgeLean.Foundations.Library.Families.ManifoldGlobalFlow
public import HodgeLean.Foundations.Library.Families.EhresmannFlowLine
public import HodgeLean.Foundations.Library.Families.FlowBoxHomeomorph

@[expose] public section

/-! # Ehresmann unit C₁: the core of Ehresmann's theorem (flow box over a chart of the base)

Ehresmann's theorem (`ehresmann_locallyTrivial_aux`), core step:
`exists_preimageHomeomorph_of_isSubmersion_of_isProperMap`. A proper `C^∞` submersion
`f : X → Y` of finite-dimensional boundaryless manifolds, `X` Hausdorff and second countable, `Y`
Hausdorff, is a product over some open `U ∋ y`: `f ⁻¹' U ≃ₜ U × f ⁻¹' {y}` over `U`.

Route: `c = extChartAt J y` and `r > 0` with `closedBall (c y) (2r)` inside
the open target of `c`; `b = Module.finBasis ℝ E'`; for each `i` the lift `V i` of the chart
direction `b i` with compact support (unit E3, `exists_lift_vectorField_of_isSubmersion`); its
global flow `φ i` (unit F2, `exists_isMIntegralCurve_of_compactSupport`, chosen pointwise),
continuous (unit F4, `continuous_flow_of_compactSupport`) with the group law (unit F3,
`flow_add_of_isMIntegralCurve`); the chart image of each flow line follows the line
`c (f x) + t • b i` while it stays in `ball (c y) r` (unit G,
`extChart_comp_integralCurve_eq_line`); then the flow box over the chart box (unit H,
`exists_preimageHomeomorph_of_flows`).
No surjectivity is used: if `f ⁻¹' {y}` is empty, so is `f ⁻¹' U`.
Consumer: the body of `ehresmann_locallyTrivial_aux` (unit C₂, `EhresmannTrivialityProofs.lean`),
with unit E0 (`exists_trivialization_of_preimageHomeomorph`). -/

noncomputable section

open scoped Topology Manifold ContDiff
open Set Function Metric

namespace HodgeLean.Foundations.Library.Families.EhresmannFlow

/-- **Unit C₁: the core of Ehresmann's theorem.** A proper `C^∞` submersion `f : X → Y` between
finite-dimensional boundaryless real manifolds, `X` Hausdorff and second countable and `Y`
Hausdorff, is a product near every `y : Y`: there are an open `U ∋ y` and a homeomorphism
`f ⁻¹' U ≃ₜ U × f ⁻¹' {y}` whose first component is `f`. Source: Voisin, Hodge Theory and Complex
Algebraic Geometry I (2002 edition), §9.1.1, proof of Theorem 9.3 (Ehresmann; flows of lifts of the
coordinate fields of a chart of the base), citation not checked against the text; Lee, Introduction
to Smooth Manifolds, 2nd ed. (2012), Ch. 9, Theorem 9.16 (compactly supported fields have global
flows), citation not checked against the text; -/
theorem exists_preimageHomeomorph_of_isSubmersion_of_isProperMap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    [T2Space X] [SecondCountableTopology X]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type*} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H') [J.Boundaryless]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J ∞ Y] [T2Space Y]
    (f : X → Y) (hf : Manifold.IsSubmersion I J ∞ f) (hproper : IsProperMap f) (y : Y) :
    ∃ (U : Set Y) (_ : IsOpen U) (_ : y ∈ U) (Φ : f ⁻¹' U ≃ₜ U × f ⁻¹' {y}),
      ∀ z, ((Φ z).1 : Y) = f z := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have h1 : (1 : ℕ∞ω) ≤ ∞ := ENat.LEInfty.out
  -- the chart box: `closedBall (c y) (2 r) ⊆ c.target`
  obtain ⟨ε, hε, hεT⟩ := Metric.isOpen_iff.1 (isOpen_extChartAt_target (I := J) y)
    (extChartAt J y y) (mem_extChartAt_target (I := J) y)
  have hr : 0 < ε / 4 := by positivity
  have hball2 : closedBall (extChartAt J y y) (2 * (ε / 4)) ⊆ (extChartAt J y).target :=
    (closedBall_subset_ball (by linarith)).trans hεT
  have hball : ball (extChartAt J y y) (ε / 4) ⊆ (extChartAt J y).target :=
    ball_subset_closedBall.trans ((closedBall_subset_closedBall (by linarith)).trans hball2)
  -- lifts of the basis directions (unit E3)
  choose V hVs hVK hVd using fun i : Fin (Module.finrank ℝ E') ↦
    exists_lift_vectorField_of_isSubmersion hf hproper y hr hball2 (Module.finBasis ℝ E' i)
  have hV1 : ∀ i, ContMDiff I I.tangent 1 (fun x ↦ (⟨x, V i x⟩ : TangentBundle I X)) :=
    fun i ↦ (hVs i).of_le h1
  -- their global flows (units F2, F3, F4)
  choose γ hγ0 hγ using fun (i : Fin (Module.finrank ℝ E')) (x : X) ↦
    exists_isMIntegralCurve_of_compactSupport (hV1 i) (hVK i) x
  have hφ : ∀ i x, γ i x 0 = x ∧ IsMIntegralCurve (fun t ↦ γ i x t) (V i) :=
    fun i x ↦ ⟨hγ0 i x, hγ i x⟩
  -- the flow box over the chart box (unit H), with the line law from unit G
  refine exists_preimageHomeomorph_of_flows f hf.contMDiff.continuous (extChartAt J y)
    (isOpen_extChartAt_source y) (continuousOn_extChartAt y) y (mem_extChartAt_source y) hr
    (Module.finBasis ℝ E') (fun i t x ↦ γ i x t)
    (fun i ↦ continuous_flow_of_compactSupport (hV1 i) (hVK i) (φ := fun t x ↦ γ i x t) (hφ i))
    (fun i x ↦ hγ0 i x)
    (fun i s t x ↦ flow_add_of_isMIntegralCurve (hV1 i) (φ := fun t x ↦ γ i x t) (hφ i) s t x) ?_
  intro i x t hx hseg
  have hx' : f (γ i x 0) ∈ (extChartAt J y).source := by rw [hγ0 i x]; exact hx
  have hseg' : ∀ s ∈ uIcc 0 t, extChartAt J y (f (γ i x 0)) + s • Module.finBasis ℝ E' i ∈
      ball (extChartAt J y y) (ε / 4) := by
    rw [hγ0 i x]; exact hseg
  obtain ⟨hmem, hline⟩ := extChart_comp_integralCurve_eq_line (hf.contMDiff.of_le h1) y
    (Module.finBasis ℝ E' i) hball (hVd i) (hγ i x) hx' hseg'
  refine ⟨hmem, hline.trans ?_⟩
  rw [hγ0 i x]

end HodgeLean.Foundations.Library.Families.EhresmannFlow

#print axioms HodgeLean.Foundations.Library.Families.EhresmannFlow.exists_preimageHomeomorph_of_isSubmersion_of_isProperMap
