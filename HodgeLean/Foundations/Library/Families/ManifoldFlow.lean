module
-- shake: keep-all

public import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! # Flows of vector fields on manifolds: local flow (F1) and group law (F3)

- `exists_localFlow_continuousOn` (F1): a `C¹` vector field on a boundaryless manifold modelled on a
  Banach space has, near every point `x₀`, a local flow with one time `ε` for all initial points of a
  neighbourhood `N` of `x₀`, continuous in `(t, x)` on `Ioo (-ε) ε ×ˢ N`. Route: the chart
  representative of `v` at `x₀` (`chartRep_contDiffAt`), Mathlib's Picard-Lindelöf local flow in a
  Banach space continuous in the initial point
  (`IsPicardLindelof.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn`), shrunk so the
  chart curves stay in the interior of the chart target, read back on `M` through
  `hasMFDerivAt_extChartAt_symm_comp_of_hasDerivAt`.
- `flow_add_of_isMIntegralCurve` (F3): a family of global integral curves `φ · x` starting at `x`
  satisfies `φ (s + t) = φ s ∘ φ t`, from Mathlib's uniqueness of global integral curves. -/

@[expose] public section

noncomputable section

open scoped Topology Manifold
open Set Function Metric

namespace HodgeLean.Foundations.Library.Families.EhresmannFlow

section ChartSteps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {v : (x : M) → TangentSpace I x}

/-- The chart representative at `x₀` of a `C¹` vector field is `C¹` at the chart point of an
interior point `x₀`: `z ↦ tangentCoordChange I y x₀ y (v y)` with `y = (extChartAt I x₀).symm z`.
Source: Lee, Introduction to Smooth Manifolds, 2nd ed. (2012), Ch. 8, Prop. 8.1 (smoothness of
vector fields in coordinates; citation not checked against the text); Mathlib
`Bundle.contMDiffAt_section_iff`. -/
theorem chartRep_contDiffAt {x₀ : M}
    (hv : ContMDiffAt I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) x₀)
    (hx : I.IsInteriorPoint x₀) :
    ContDiffAt ℝ 1 (fun z ↦ tangentCoordChange I ((extChartAt I x₀).symm z) x₀
      ((extChartAt I x₀).symm z) (v ((extChartAt I x₀).symm z))) (extChartAt I x₀ x₀) := by
  have h1 := (Bundle.contMDiffAt_section_iff x₀).1 hv
  rw [contMDiffAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt] at h1
  exact h1.contDiffAt (range_mem_nhds_isInteriorPoint hx)

/-- The derivative of `(extChartAt I x₀).symm` within `range I` at the chart point of `x` undoes the
coordinate change from the chart at `x` to the chart at `x₀`.
Source: Mathlib `mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt'`,
`TangentBundle.continuousLinearMapAt_trivializationAt`. -/
theorem mfderivWithin_extChartAt_symm_tangentCoordChange {x₀ x : M}
    (hx : x ∈ (extChartAt I x₀).source) (u : E) :
    mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm (range I) (extChartAt I x₀ x)
      (tangentCoordChange I x x₀ x u) = u := by
  have hx' : x ∈ (chartAt H x₀).source := by rwa [extChartAt_source] at hx
  have h1 := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := I) hx
  rw [← TangentBundle.continuousLinearMapAt_trivializationAt hx',
    TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hx'] at h1
  exact DFunLike.congr_fun h1 u

/-- A curve `c` in the chart at `x₀` with derivative `w` at `t`, staying in the interior of the chart
target, reads back on `M` with derivative the image of `w` under the derivative of the inverse chart.
Source: Mathlib `HasMFDerivAt.comp`, `mdifferentiableWithinAt_extChartAt_symm`. -/
theorem hasMFDerivAt_extChartAt_symm_comp {x₀ : M} {c : ℝ → E} {t : ℝ} {w : E}
    (hc : c t ∈ interior (extChartAt I x₀).target) (h : HasDerivAt c w t) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I ((extChartAt I x₀).symm ∘ c) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm (range I) (c t) w)) := by
  have hct : c t ∈ (extChartAt I x₀).target := interior_subset hc
  have hrange : range I ∈ 𝓝 (c t) :=
    Filter.mem_of_superset (isOpen_interior.mem_nhds hc)
      (interior_subset.trans (extChartAt_target_subset_range x₀))
  have hsymm := ((mdifferentiableWithinAt_extChartAt_symm hct).hasMFDerivWithinAt).hasMFDerivAt
    hrange
  have hcM : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c t ((1 : ℝ →L[ℝ] ℝ).smulRight w) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr h.hasFDerivAt
  refine (hsymm.comp t hcM).congr_mfderiv ?_
  refine ContinuousLinearMap.ext_ring ?_
  exact map_smul (mfderivWithin 𝓘(ℝ, E) I (extChartAt I x₀).symm (range I) (c t)) (1 : ℝ) w

/-- A curve in the chart at `x₀` solving the chart equation of `v` at `t`, staying in the interior of
the chart target, reads back on `M` as a curve tangent to `v` at `t`. Source: Lee, Introduction to
Smooth Manifolds, 2nd ed. (2012), Ch. 9, proof of Prop. 9.2 (integral curves in coordinates; citation
not checked against the text); Mathlib proof of `exists_isMIntegralCurveAt_of_contMDiffAt`. -/
theorem hasMFDerivAt_extChartAt_symm_comp_of_hasDerivAt {x₀ : M} {c : ℝ → E} {t : ℝ}
    (hc : c t ∈ interior (extChartAt I x₀).target)
    (h : HasDerivAt c (tangentCoordChange I ((extChartAt I x₀).symm (c t)) x₀
      ((extChartAt I x₀).symm (c t)) (v ((extChartAt I x₀).symm (c t)))) t) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I ((extChartAt I x₀).symm ∘ c) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (v ((extChartAt I x₀).symm (c t)))) := by
  have hct : c t ∈ (extChartAt I x₀).target := interior_subset hc
  have hxs : (extChartAt I x₀).symm (c t) ∈ (extChartAt I x₀).source :=
    (extChartAt I x₀).map_target hct
  have key := mfderivWithin_extChartAt_symm_tangentCoordChange hxs
    (v ((extChartAt I x₀).symm (c t)))
  rw [(extChartAt I x₀).right_inv hct] at key
  refine (hasMFDerivAt_extChartAt_symm_comp hc h).congr_mfderiv ?_
  rw [key]

end ChartSteps

/-- **F1: local flow with uniform time, continuous in `(t, x)`.** A `C¹` vector field `v` on a
boundaryless manifold modelled on a Banach space has, near every point `x₀`, one time `ε > 0`, a
neighbourhood `N` of `x₀` and a map `φ` such that each `φ · x` (`x ∈ N`) is an integral curve of `v`
on `Ioo (-ε) ε` starting at `x`, and `(t, x) ↦ φ t x` is continuous on `Ioo (-ε) ε ×ˢ N`.
Source: Lee, Introduction to Smooth Manifolds, 2nd ed. (2012), Ch. 9, Theorem 9.12 (fundamental
theorem on flows), local part of the proof (citation not checked against the text); Mathlib
`IsPicardLindelof.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn`. -/
theorem exists_localFlow_continuousOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [BoundarylessManifold I M] {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) (x₀ : M) :
    ∃ ε > (0 : ℝ), ∃ N ∈ 𝓝 x₀, ∃ φ : ℝ → M → M,
      (∀ x ∈ N, φ 0 x = x ∧ IsMIntegralCurveOn (fun t ↦ φ t x) v (Ioo (-ε) ε)) ∧
      ContinuousOn (fun p : ℝ × M ↦ φ p.1 p.2) (Ioo (-ε) ε ×ˢ N) := by
  have hx₀ : I.IsInteriorPoint x₀ := BoundarylessManifold.isInteriorPoint
  have hint : extChartAt I x₀ x₀ ∈ interior (extChartAt I x₀).target := I.isInteriorPoint_iff.mp hx₀
  -- Picard-Lindelöf for the chart representative, all initial points of a closed ball at once
  obtain ⟨ε, hε, a, r, L, K, hr, hpl⟩ :=
    IsPicardLindelof.of_contDiffAt_one (chartRep_contDiffAt (hv x₀) hx₀)
  obtain ⟨α, hα, hαc⟩ := (hpl 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  have hr0 : (0 : ℝ) < r := NNReal.coe_pos.mpr hr
  have hαz : ∀ z ∈ closedBall (extChartAt I x₀ x₀) r, α (z, 0) = z := fun z hz ↦ (hα z hz).1
  have hS : closedBall (extChartAt I x₀ x₀) r ×ˢ Icc (0 - ε) (0 + ε) ∈
      𝓝 (extChartAt I x₀ x₀, (0 : ℝ)) :=
    prod_mem_nhds (closedBall_mem_nhds _ hr0) (Icc_mem_nhds (by linarith) (by linarith))
  have hS' : closedBall (extChartAt I x₀ x₀) r ×ˢ Ioo (-ε) ε ∈
      𝓝 (extChartAt I x₀ x₀, (0 : ℝ)) :=
    prod_mem_nhds (closedBall_mem_nhds _ hr0) (Ioo_mem_nhds (by linarith) hε)
  have hα0 : α (extChartAt I x₀ x₀, 0) = extChartAt I x₀ x₀ :=
    hαz _ (mem_closedBall_self hr0.le)
  -- keep the chart curves in the interior of the chart target
  have hpre : α ⁻¹' interior (extChartAt I x₀).target ∈ 𝓝 (extChartAt I x₀ x₀, (0 : ℝ)) :=
    (hαc.continuousAt hS).preimage_mem_nhds (by rw [hα0]; exact isOpen_interior.mem_nhds hint)
  obtain ⟨u, hu, w, hw, huw⟩ := mem_nhds_prod_iff.mp (Filter.inter_mem hpre hS')
  obtain ⟨δ, hδ, hδw⟩ := Metric.mem_nhds_iff.mp hw
  have hball : Ioo (-δ) δ ⊆ w := by
    intro t ht
    apply hδw
    rw [Real.ball_eq_Ioo, zero_sub, zero_add]
    exact ht
  have h0w : (0 : ℝ) ∈ w := mem_of_mem_nhds hw
  -- facts at a point of `u ×ˢ Ioo (-δ) δ`
  have hmem : ∀ z ∈ u, ∀ t ∈ Ioo (-δ) δ,
      α (z, t) ∈ interior (extChartAt I x₀).target ∧
        z ∈ closedBall (extChartAt I x₀ x₀) r ∧ t ∈ Ioo (-ε) ε := by
    intro z hz t ht
    have h := huw (mk_mem_prod hz (hball ht))
    exact ⟨h.1, h.2.1, h.2.2⟩
  have hball0 : ∀ z ∈ u, z ∈ closedBall (extChartAt I x₀ x₀) r := fun z hz ↦
    (huw (mk_mem_prod hz h0w)).2.1
  refine ⟨δ, hδ, (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' u,
    Filter.inter_mem (extChartAt_source_mem_nhds x₀)
      ((continuousAt_extChartAt x₀).preimage_mem_nhds hu),
    fun t x ↦ (extChartAt I x₀).symm (α (extChartAt I x₀ x, t)), fun x hx ↦ ⟨?_, ?_⟩, ?_⟩
  · -- initial value
    change (extChartAt I x₀).symm (α (extChartAt I x₀ x, 0)) = x
    rw [hαz _ (hball0 _ hx.2), (extChartAt I x₀).left_inv hx.1]
  · -- integral curve on `Ioo (-δ) δ`
    intro t ht
    obtain ⟨hint', hz, htε⟩ := hmem _ hx.2 t ht
    have hd := ((hα _ hz).2 t (Ioo_subset_Icc_self (by
      rw [zero_sub, zero_add]; exact htε))).hasDerivAt
      (Icc_mem_nhds (by linarith [htε.1]) (by linarith [htε.2]))
    exact (hasMFDerivAt_extChartAt_symm_comp_of_hasDerivAt
      (c := fun s ↦ α (extChartAt I x₀ x, s)) hint' hd).hasMFDerivWithinAt
  · -- joint continuity
    have hsnd : MapsTo Prod.snd (Ioo (-δ) δ ×ˢ ((extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' u))
        (extChartAt I x₀).source := fun p hp ↦ hp.2.1
    have hpair : ContinuousOn (fun p : ℝ × M ↦ (extChartAt I x₀ p.2, p.1))
        (Ioo (-δ) δ ×ˢ ((extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' u)) :=
      ((continuousOn_extChartAt x₀).comp continuousOn_snd hsnd).prodMk continuousOn_fst
    have hα' : ContinuousOn α (closedBall (extChartAt I x₀ x₀) r ×ˢ Icc (0 - ε) (0 + ε)) := hαc
    have hmaps1 : MapsTo (fun p : ℝ × M ↦ (extChartAt I x₀ p.2, p.1))
        (Ioo (-δ) δ ×ˢ ((extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' u))
        (closedBall (extChartAt I x₀ x₀) r ×ˢ Icc (0 - ε) (0 + ε)) := by
      intro p hp
      obtain ⟨-, hz, htε⟩ := hmem _ hp.2.2 p.1 hp.1
      exact mk_mem_prod hz (Ioo_subset_Icc_self (by rw [zero_sub, zero_add]; exact htε))
    have hmaps2 : MapsTo (α ∘ fun p : ℝ × M ↦ (extChartAt I x₀ p.2, p.1))
        (Ioo (-δ) δ ×ˢ ((extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' u))
        (extChartAt I x₀).target := fun p hp ↦ interior_subset (hmem _ hp.2.2 p.1 hp.1).1
    exact (continuousOn_extChartAt_symm x₀).comp (hα'.comp hpair hmaps1) hmaps2

/-- **F3: group law of a flow.** If every `φ · x` is a global integral curve of the `C¹` vector field
`v` starting at `x`, then `φ (s + t) x = φ s (φ t x)`. Source: Lee, Introduction to Smooth Manifolds,
2nd ed. (2012), Ch. 9, Theorem 9.12 (group laws), citation not checked against the text; Mathlib
`isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless`. -/
theorem flow_add_of_isMIntegralCurve
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
    [BoundarylessManifold I M] {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    {φ : ℝ → M → M} (hφ : ∀ x, φ 0 x = x ∧ IsMIntegralCurve (fun t ↦ φ t x) v)
    (s t : ℝ) (x : M) :
    φ (s + t) x = φ s (φ t x) := by
  have h1 : IsMIntegralCurve ((fun r ↦ φ r x) ∘ (· + t)) v := (hφ x).2.comp_add t
  have h2 : IsMIntegralCurve (fun r ↦ φ r (φ t x)) v := (hφ (φ t x)).2
  have h0 : ((fun r ↦ φ r x) ∘ (· + t)) 0 = (fun r ↦ φ r (φ t x)) 0 := by
    simp only [Function.comp_apply, zero_add, (hφ (φ t x)).1]
  exact congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless hv h1 h2 h0) s

end HodgeLean.Foundations.Library.Families.EhresmannFlow
