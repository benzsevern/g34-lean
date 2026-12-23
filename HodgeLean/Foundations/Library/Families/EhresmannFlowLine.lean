module
-- shake: keep-all

public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Topology.Order.IntermediateValue

/-! # Ehresmann flow, unit G: the chart image of an integral curve of a lift follows a line

Unit G of the split of Ehresmann's theorem (a) `ehresmann_locallyTrivial_aux`. Let `c` be the
extended chart of `Y` at `y`, `f : X → Y` a `C¹` map and `V` a vector field on `X` whose image under
the chart derivative of `c ∘ f` is the constant vector `w` wherever `c ∘ f` lands in the ball
`B(c y, r) ⊆ c.target`. Then along an integral curve `γ` of `V`, the chart image `c (f (γ s))` moves
on the line `c (f (γ 0)) + s • w` for as long as that line stays in the ball
(`EhresmannFlow.extChart_comp_integralCurve_eq_line`). Used in
`exists_preimageHomeomorph_of_isSubmersion_of_isProperMap`, which passes it to the flow box as the
hypothesis `hφline`.

Proof: `hasDerivAt_extChart_comp_integralCurve` (chain rule: the curve has derivative `w` while it
stays in the chart ball), then a connectedness argument on `uIcc 0 t`: the set of times where `f ∘ γ`
lies in the chart ball and `c ∘ f ∘ γ` agrees with the line is open in `ℝ` (zero derivative of the
difference on a small interval), and its closure meets `uIcc 0 t` only inside it (limits of points
on the line inside `c.target` are pulled back by the continuous `c.symm`; `T2Space Y` identifies the
two limits). -/

public section

noncomputable section

open Set Filter
open scoped Manifold Topology

namespace HodgeLean.Foundations.Library.Families.EhresmannFlowLine

/-- **Derivative of the chart image of an integral curve.** If `γ` is an integral curve of `V`,
`f (γ s)` lies in the source of the extended chart `c = extChartAt J y` and the chart derivative of
`c ∘ f` at `γ s` sends `V (γ s)` to `w`, then `s' ↦ c (f (γ s'))` has derivative `w` at `s`.
Source: Lee, Introduction to Smooth Manifolds, 2nd ed. (2012), Ch. 3 (chain rule for differentials)
and Ch. 9, Prop. 9.6 (naturality of integral curves), citation not checked against the text; Mathlib
`mfderiv_comp_apply`, `mdifferentiableAt_extChartAt`, `mfderiv_eq_fderiv`. -/
theorem hasDerivAt_extChart_comp_integralCurve
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J 1 Y]
    {f : X → Y} (hf : ContMDiff I J 1 f) (y : Y) (w : E')
    {V : (x : X) → TangentSpace I x} {γ : ℝ → X} (hγ : IsMIntegralCurve γ V) {s : ℝ}
    (hs : f (γ s) ∈ (extChartAt J y).source)
    (hw : mfderiv I 𝓘(ℝ, E') (extChartAt J y ∘ f) (γ s) (V (γ s)) = w) :
    HasDerivAt (fun s' ↦ extChartAt J y (f (γ s'))) w s := by
  have hsc : f (γ s) ∈ (chartAt H' y).source := by
    rw [← extChartAt_source J y]
    exact hs
  have hcf : MDifferentiableAt I 𝓘(ℝ, E') (extChartAt J y ∘ f) (γ s) :=
    (mdifferentiableAt_extChartAt hsc).comp (γ s) ((hf (γ s)).mdifferentiableAt one_ne_zero)
  have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ s := (hγ s).mdifferentiableAt
  have hd : DifferentiableAt ℝ (fun s' ↦ extChartAt J y (f (γ s'))) s :=
    (hcf.comp s hγd).differentiableAt
  -- the velocity of `γ` at `s` is `V (γ s)`
  have hγ1 : mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ) = V (γ s) := by
    rw [(hγ s).mfderiv]
    exact one_smul ℝ (V (γ s))
  have hderiv : deriv (fun s' ↦ extChartAt J y (f (γ s'))) s = w := by
    have e1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E') ((extChartAt J y ∘ f) ∘ γ) s (1 : ℝ) =
        deriv (fun s' ↦ extChartAt J y (f (γ s'))) s := by
      rw [mfderiv_eq_fderiv]
      rfl
    rw [← e1, mfderiv_comp_apply s hcf hγd (1 : ℝ), hγ1]
    exact hw
  rw [← hderiv]
  exact hd.hasDerivAt

end HodgeLean.Foundations.Library.Families.EhresmannFlowLine

namespace HodgeLean.Foundations.Library.Families.EhresmannFlow

/-- **Unit G: the chart image of an integral curve of a lift follows the line.** Let
`c = extChartAt J y`, `f : X → Y` a `C¹` map and `V` a vector field on `X` with `D(c ∘ f)(V x) = w`
whenever `f x ∈ c.source` and `c (f x) ∈ B(c y, r) ⊆ c.target`. If `γ` is an integral curve of `V`
with `f (γ 0) ∈ c.source` and the segment `c (f (γ 0)) + s • w`, `s ∈ uIcc 0 t`, stays in
`B(c y, r)`, then `f (γ t) ∈ c.source` and `c (f (γ t)) = c (f (γ 0)) + t • w`. Source: Voisin,
Hodge Theory and Complex Algebraic Geometry I (2002), §9.1.1, proof of Theorem 9.3 (Ehresmann),
citation not checked against the text; Lee, Introduction to Smooth Manifolds, 2nd ed. (2012), Ch. 9,
Prop. 9.6 (integral curves of related fields), citation not checked against the text. -/
theorem extChart_comp_integralCurve_eq_line
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J 1 Y] [T2Space Y]
    {f : X → Y} (hf : ContMDiff I J 1 f) (y : Y) {r : ℝ} (w : E')
    (hball : Metric.ball (extChartAt J y y) r ⊆ (extChartAt J y).target)
    {V : (x : X) → TangentSpace I x}
    (hV : ∀ x, f x ∈ (extChartAt J y).source →
      extChartAt J y (f x) ∈ Metric.ball (extChartAt J y y) r →
      mfderiv I 𝓘(ℝ, E') (extChartAt J y ∘ f) x (V x) = w)
    {γ : ℝ → X} (hγ : IsMIntegralCurve γ V) (hγ0 : f (γ 0) ∈ (extChartAt J y).source) {t : ℝ}
    (hseg : ∀ s ∈ uIcc 0 t,
      extChartAt J y (f (γ 0)) + s • w ∈ Metric.ball (extChartAt J y y) r) :
    f (γ t) ∈ (extChartAt J y).source ∧
      extChartAt J y (f (γ t)) = extChartAt J y (f (γ 0)) + t • w := by
  -- the times where `f ∘ γ` lies in the chart ball form an open set `O`
  have hfγ : Continuous (fun s ↦ f (γ s)) := hf.continuous.comp hγ.continuous
  have hO : IsOpen ((fun s ↦ f (γ s)) ⁻¹'
      ((extChartAt J y).source ∩ extChartAt J y ⁻¹' Metric.ball (extChartAt J y y) r)) :=
    ((continuousOn_extChartAt (I := J) y).isOpen_inter_preimage
      (isOpen_extChartAt_source (I := J) y) Metric.isOpen_ball).preimage hfγ
  -- on `O`, the chart image minus the line has derivative zero
  have hderiv : ∀ s ∈ (fun s ↦ f (γ s)) ⁻¹'
      ((extChartAt J y).source ∩ extChartAt J y ⁻¹' Metric.ball (extChartAt J y y) r),
      HasDerivAt (fun s' ↦ extChartAt J y (f (γ s')) - s' • w) 0 s := by
    intro s hs
    have h1 := EhresmannFlowLine.hasDerivAt_extChart_comp_integralCurve hf y w hγ hs.1
      (hV (γ s) hs.1 hs.2)
    have h2 : HasDerivAt (fun s' : ℝ ↦ s' • w) w s :=
      ((hasDerivAt_id' (x := s)).smul_const w).congr_deriv (one_smul ℝ w)
    exact (h1.sub h2).congr_deriv (sub_self w)
  -- the good times: in `O` and on the line
  let u : Set ℝ := {s | s ∈ (fun s ↦ f (γ s)) ⁻¹'
      ((extChartAt J y).source ∩ extChartAt J y ⁻¹' Metric.ball (extChartAt J y y) r) ∧
      extChartAt J y (f (γ s)) = extChartAt J y (f (γ 0)) + s • w}
  have hu : IsOpen u := by
    rw [Metric.isOpen_iff]
    rintro s ⟨hsO, hs⟩
    obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.mp hO s hsO
    refine ⟨ε, hε, fun s' hs' ↦ ⟨hεO hs', ?_⟩⟩
    have hconst : ‖(extChartAt J y (f (γ s')) - s' • w) - (extChartAt J y (f (γ s)) - s • w)‖ ≤
        0 * ‖s' - s‖ :=
      (convex_ball s ε).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s' ↦ extChartAt J y (f (γ s')) - s' • w) (f' := fun _ ↦ (0 : E'))
        (fun x hx ↦ (hderiv x (hεO hx)).hasDerivWithinAt) (fun _ _ ↦ by simp)
        (Metric.mem_ball_self hε) hs'
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero, hs, add_sub_cancel_right,
      sub_eq_iff_eq_add] at hconst
    exact hconst
  -- connectedness of `uIcc 0 t`
  have hT : uIcc 0 t ⊆ u := by
    refine isPreconnected_uIcc.subset_of_closure_inter_subset hu ⟨0, left_mem_uIcc, ?_⟩ ?_
    · have h0 := hseg 0 left_mem_uIcc
      rw [zero_smul, add_zero] at h0
      refine ⟨⟨hγ0, h0⟩, ?_⟩
      rw [zero_smul, add_zero]
    · rintro s ⟨hsu, hsT⟩
      have hp := hseg s hsT
      have hpt := hball hp
      have : (𝓝[u] s).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hsu
      have hlim1 : Tendsto (fun s' ↦ f (γ s')) (𝓝[u] s) (𝓝 (f (γ s))) :=
        hfγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hline : Continuous (fun s' : ℝ ↦ extChartAt J y (f (γ 0)) + s' • w) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hlim2 : Tendsto (fun s' ↦ (extChartAt J y).symm (extChartAt J y (f (γ 0)) + s' • w))
          (𝓝[u] s) (𝓝 ((extChartAt J y).symm (extChartAt J y (f (γ 0)) + s • w))) :=
        ((continuousAt_extChartAt_symm'' hpt).tendsto.comp
          hline.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      have heq : (fun s' ↦ f (γ s')) =ᶠ[𝓝[u] s]
          (fun s' ↦ (extChartAt J y).symm (extChartAt J y (f (γ 0)) + s' • w)) := by
        filter_upwards [self_mem_nhdsWithin] with s' hs'
        rw [← hs'.2]
        exact ((extChartAt J y).left_inv hs'.1.1).symm
      have hfs : f (γ s) = (extChartAt J y).symm (extChartAt J y (f (γ 0)) + s • w) :=
        tendsto_nhds_unique_of_eventuallyEq hlim1 hlim2 heq
      have hsrc : f (γ s) ∈ (extChartAt J y).source := by
        rw [hfs]
        exact (extChartAt J y).map_target hpt
      have hval : extChartAt J y (f (γ s)) = extChartAt J y (f (γ 0)) + s • w := by
        rw [hfs]
        exact (extChartAt J y).right_inv hpt
      refine ⟨⟨hsrc, ?_⟩, hval⟩
      show extChartAt J y (f (γ s)) ∈ Metric.ball (extChartAt J y y) r
      rw [hval]
      exact hp
  obtain ⟨⟨hsrc, -⟩, hval⟩ := hT right_mem_uIcc
  exact ⟨hsrc, hval⟩

end HodgeLean.Foundations.Library.Families.EhresmannFlow

#print axioms HodgeLean.Foundations.Library.Families.EhresmannFlowLine.hasDerivAt_extChart_comp_integralCurve
#print axioms HodgeLean.Foundations.Library.Families.EhresmannFlow.extChart_comp_integralCurve_eq_line
