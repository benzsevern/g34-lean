module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Families.ManifoldFlow
public import Mathlib.Geometry.Manifold.IntegralCurve.UniformTime

/-! # Global flow of a compactly supported vector field: global curves (F2) and continuity (F4)

Units F1 and F3 are in `ManifoldFlow`.
- `exists_isMIntegralCurve_of_compactSupport` (F2): a compactly supported `C¹` vector field on a
  Hausdorff boundaryless manifold modelled on a Banach space has a global integral curve through
  every point. Route: the local flows of F1 near the points of the compact set `K` give one time
  `δ > 0` for all initial points of `K` (tube lemma,
  `exists_pos_forall_abs_lt_of_isCompact`); off `K` the constant curve; then apply Mathlib's
  uniform-time lemma `exists_isMIntegralCurve_of_isMIntegralCurveOn`.
- `continuous_flow_of_compactSupport` (F4): a family `φ` of global integral curves `φ · x` starting
  at `x` of such a field is jointly continuous in `(t, x)`. Route: `φ` agrees with the F1 local
  flows (uniqueness), so it is continuous at `(s, x)` for `|s| < δ`, `δ` uniform over `K`
  (`exists_pos_continuousAt_flow`); off `K` it is the projection (`flow_eq_self_of_eq_zero`). The
  times `s` at which `φ` is continuous at every `(s, x)` are closed under addition by the group law
  F3 (`continuousAt_flow_add`), and every real number is `n * a` with `|a| < δ`. -/

@[expose] public section

noncomputable section

open scoped Topology Manifold
open Set Function Metric

namespace HodgeLean.Foundations.Library.Families.EhresmannFlow

/-- **Uniform time over a compact set.** If a property `P s y` holds for all `(s, y)` near
`(0, y₀)`, for every `y₀` in a compact set `K`, then one `δ > 0` serves all `|s| < δ` and all
`y ∈ K`. Source: Munkres, Topology, 2nd ed. (2000), §26, Lemma 26.8 (tube lemma; citation not
checked against the text); Mathlib `IsCompact.eventually_forall_of_forall_eventually`. -/
theorem exists_pos_forall_abs_lt_of_isCompact {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {P : ℝ → X → Prop}
    (hP : ∀ y ∈ K, ∀ᶠ z : ℝ × X in 𝓝 ((0 : ℝ), y), P z.1 z.2) :
    ∃ δ > (0 : ℝ), ∀ s : ℝ, |s| < δ → ∀ y ∈ K, P s y := by
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp (hK.eventually_forall_of_forall_eventually hP)
  refine ⟨δ, hδ, fun s hs y hy ↦ h ?_ y hy⟩
  rwa [Real.dist_eq, sub_zero]

section FlowSteps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {v : (x : M) → TangentSpace I x}

/-- Near every point `(0, x₀)`, the initial point `y` has an integral curve of `v` on
`Ioo (-|s|) |s|` starting at `y` (from the F1 local flow at `x₀`). Source: Lee, Introduction to
Smooth Manifolds, 2nd ed. (2012), Ch. 9, Theorem 9.12 (fundamental theorem on flows), local part
(citation not checked against the text); `exists_localFlow_continuousOn`. -/
theorem eventually_exists_isMIntegralCurveOn [CompleteSpace E] [BoundarylessManifold I M]
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) (x₀ : M) :
    ∀ᶠ z : ℝ × M in 𝓝 ((0 : ℝ), x₀),
      ∃ γ : ℝ → M, γ 0 = z.2 ∧ IsMIntegralCurveOn γ v (Ioo (-|z.1|) |z.1|) := by
  obtain ⟨ε, hε, N, hN, ψ, hψ, -⟩ := exists_localFlow_continuousOn hv x₀
  have hmem : Ioo (-ε) ε ×ˢ N ∈ 𝓝 ((0 : ℝ), x₀) :=
    prod_mem_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hε) hε) hN
  filter_upwards [hmem] with z hz
  have habs : |z.1| < ε := abs_lt.mpr hz.1
  exact ⟨fun t ↦ ψ t z.2, (hψ z.2 hz.2).1,
    (hψ z.2 hz.2).2.mono (Ioo_subset_Ioo (neg_le_neg habs.le) habs.le)⟩

/-- **A flow is the identity at a zero of the field.** If every `φ · x` is a global integral curve
of `v` starting at `x` and `v x = 0`, then `φ t x = x` for all `t`. Source: Lee, Introduction to
Smooth Manifolds, 2nd ed. (2012), Ch. 9 (integral curves through a zero of a vector field are
constant; citation not checked against the text); Mathlib `isMIntegralCurve_const`,
`isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless`. -/
theorem flow_eq_self_of_eq_zero [T2Space M] [BoundarylessManifold I M]
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    {φ : ℝ → M → M} (hφ : ∀ x, φ 0 x = x ∧ IsMIntegralCurve (fun t ↦ φ t x) v)
    {x : M} (hx : v x = 0) (t : ℝ) : φ t x = x :=
  congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) hv (hφ x).2
    (isMIntegralCurve_const hx) (hφ x).1) t

/-- **A global flow agrees with a local flow.** If every `φ · x` is a global integral curve of `v`
starting at `x`, and `ψ · x` is an integral curve on `Ioo (-ε) ε` starting at `x` for `x ∈ N`, then
`φ t x = ψ t x` there.
Source: Mathlib `isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless`. -/
theorem flow_eq_localFlow [T2Space M] [BoundarylessManifold I M]
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    {φ : ℝ → M → M} (hφ : ∀ x, φ 0 x = x ∧ IsMIntegralCurve (fun t ↦ φ t x) v)
    {ε : ℝ} (hε : 0 < ε) {N : Set M} {ψ : ℝ → M → M}
    (hψ : ∀ x ∈ N, ψ 0 x = x ∧ IsMIntegralCurveOn (fun t ↦ ψ t x) v (Ioo (-ε) ε))
    {x : M} (hx : x ∈ N) {t : ℝ} (ht : t ∈ Ioo (-ε) ε) : φ t x = ψ t x :=
  isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (t₀ := 0) ⟨neg_lt_zero.mpr hε, hε⟩ hv
    ((hφ x).2.isMIntegralCurveOn _) (hψ x hx).2 ((hφ x).1.trans (hψ x hx).1.symm) ht

/-- **A global flow is continuous near time `0`.** If every `φ · x` is a global integral curve of
`v` starting at `x`, then `(t, x) ↦ φ t x` is continuous at every point near `(0, x₀)`. Source: Lee,
Introduction to Smooth Manifolds, 2nd ed. (2012), Ch. 9, Theorem 9.12 (fundamental theorem on flows;
citation not checked against the text); `exists_localFlow_continuousOn`, `flow_eq_localFlow`. -/
theorem eventually_continuousAt_flow [CompleteSpace E] [T2Space M] [BoundarylessManifold I M]
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    {φ : ℝ → M → M} (hφ : ∀ x, φ 0 x = x ∧ IsMIntegralCurve (fun t ↦ φ t x) v) (x₀ : M) :
    ∀ᶠ z : ℝ × M in 𝓝 ((0 : ℝ), x₀), ContinuousAt (fun p : ℝ × M ↦ φ p.1 p.2) z := by
  obtain ⟨ε, hε, N, hN, ψ, hψ, hc⟩ := exists_localFlow_continuousOn hv x₀
  have hcφ : ContinuousOn (fun p : ℝ × M ↦ φ p.1 p.2) (Ioo (-ε) ε ×ˢ N) :=
    hc.congr fun p hp ↦ flow_eq_localFlow hv hφ hε hψ hp.2 hp.1
  have hO : IsOpen (Ioo (-ε) ε ×ˢ interior N) := isOpen_Ioo.prod isOpen_interior
  have h0 : ((0 : ℝ), x₀) ∈ Ioo (-ε) ε ×ˢ interior N :=
    ⟨⟨neg_lt_zero.mpr hε, hε⟩, mem_interior_iff_mem_nhds.mpr hN⟩
  filter_upwards [hO.eventually_mem h0] with z hz
  exact hcφ.continuousAt
    (Filter.mem_of_superset (hO.mem_nhds hz) (prod_mono subset_rfl interior_subset))

/-- **A global flow of a compactly supported field is continuous for small times.** For one `δ > 0`,
`(t, x) ↦ φ t x` is continuous at every `(s, x)` with `|s| < δ`. Source: Lee, Introduction to Smooth
Manifolds, 2nd ed. (2012), Ch. 9, proof of Theorem 9.16 (compactly supported fields have global
flows; citation not checked against the text); `eventually_continuousAt_flow`,
`exists_pos_forall_abs_lt_of_isCompact`, `flow_eq_self_of_eq_zero`. -/
theorem exists_pos_continuousAt_flow [CompleteSpace E] [T2Space M] [BoundarylessManifold I M]
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hsupp : ∃ K : Set M, IsCompact K ∧ ∀ x ∉ K, v x = 0)
    {φ : ℝ → M → M} (hφ : ∀ x, φ 0 x = x ∧ IsMIntegralCurve (fun t ↦ φ t x) v) :
    ∃ δ > (0 : ℝ), ∀ s : ℝ, |s| < δ → ∀ x : M,
      ContinuousAt (fun p : ℝ × M ↦ φ p.1 p.2) (s, x) := by
  obtain ⟨K, hK, hvK⟩ := hsupp
  obtain ⟨δ, hδ, hcont⟩ := exists_pos_forall_abs_lt_of_isCompact hK
    (P := fun s x ↦ ContinuousAt (fun p : ℝ × M ↦ φ p.1 p.2) (s, x))
    (fun y _ ↦ (eventually_continuousAt_flow hv hφ y).mono fun z hz ↦ hz)
  refine ⟨δ, hδ, fun s hs x ↦ ?_⟩
  by_cases hx : x ∈ K
  · exact hcont s hs x hx
  · -- off `K` the flow is the projection on the neighbourhood `univ ×ˢ Kᶜ`
    have hmem : univ ×ˢ Kᶜ ∈ 𝓝 (s, x) :=
      (isOpen_univ.prod hK.isClosed.isOpen_compl).mem_nhds ⟨mem_univ _, hx⟩
    have hev : (fun p : ℝ × M ↦ p.2) =ᶠ[𝓝 (s, x)] (fun p : ℝ × M ↦ φ p.1 p.2) := by
      filter_upwards [hmem] with p hp
      exact (flow_eq_self_of_eq_zero hv hφ (hvK _ hp.2) p.1).symm
    exact continuousAt_snd.congr hev

/-- **Times of continuity add.** If `(t, x) ↦ φ t x` is continuous at every `(s, x)` and at every
`(t, x)`, then it is continuous at every `(s + t, x)` (group law F3).
Source: Lee, Introduction to Smooth Manifolds, 2nd ed. (2012), Ch. 9, proof of Theorem 9.12
(continuity of the flow; citation not checked against the text); `flow_add_of_isMIntegralCurve`. -/
theorem continuousAt_flow_add [T2Space M] [BoundarylessManifold I M]
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    {φ : ℝ → M → M} (hφ : ∀ x, φ 0 x = x ∧ IsMIntegralCurve (fun t ↦ φ t x) v) {s t : ℝ}
    (hs : ∀ x, ContinuousAt (fun p : ℝ × M ↦ φ p.1 p.2) (s, x))
    (ht : ∀ x, ContinuousAt (fun p : ℝ × M ↦ φ p.1 p.2) (t, x)) (x : M) :
    ContinuousAt (fun p : ℝ × M ↦ φ p.1 p.2) (s + t, x) := by
  have hsub : ContinuousAt (fun p : ℝ × M ↦ (p.1 - s, p.2)) (s + t, x) :=
    (continuousAt_fst.sub continuousAt_const).prodMk continuousAt_snd
  have h1 : ContinuousAt (fun p : ℝ × M ↦ φ (p.1 - s) p.2) (s + t, x) :=
    (ht x).comp_of_eq hsub (by simp)
  have hg : ContinuousAt (fun p : ℝ × M ↦ (s, φ (p.1 - s) p.2)) (s + t, x) :=
    continuousAt_const.prodMk h1
  have heq : ((fun p : ℝ × M ↦ φ p.1 p.2) ∘ fun p : ℝ × M ↦ (s, φ (p.1 - s) p.2)) =
      fun p : ℝ × M ↦ φ p.1 p.2 := by
    funext p
    have e : s + (p.1 - s) = p.1 := by ring
    change φ s (φ (p.1 - s) p.2) = φ p.1 p.2
    rw [← flow_add_of_isMIntegralCurve hv hφ s (p.1 - s) p.2, e]
  have hcomp := (hs (φ t x)).comp_of_eq hg (by simp)
  rwa [heq] at hcomp

end FlowSteps

/-- **F2: global integral curves of a compactly supported field.** A `C¹` vector field with compact
support on a Hausdorff boundaryless manifold modelled on a Banach space has a global integral curve
through every point. Source: Lee, Introduction to Smooth Manifolds, 2nd ed. (2012), Ch. 9, Theorem
9.16 (compactly supported fields have global flows) with Lemma 9.15 (uniform time); citation not
checked against the text; Mathlib `exists_isMIntegralCurve_of_isMIntegralCurveOn`. -/
theorem exists_isMIntegralCurve_of_compactSupport
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
    [BoundarylessManifold I M] {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hsupp : ∃ K : Set M, IsCompact K ∧ ∀ x ∉ K, v x = 0) (x : M) :
    ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ v := by
  obtain ⟨K, hK, hvK⟩ := hsupp
  obtain ⟨δ, hδ, hloc⟩ := exists_pos_forall_abs_lt_of_isCompact hK
    (P := fun s y ↦ ∃ γ : ℝ → M, γ 0 = y ∧ IsMIntegralCurveOn γ v (Ioo (-|s|) |s|))
    (fun y _ ↦ eventually_exists_isMIntegralCurveOn hv y)
  have hδ2 : |δ / 2| < δ := by
    rw [abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  refine exists_isMIntegralCurve_of_isMIntegralCurveOn hv (half_pos hδ) (fun y ↦ ?_) x
  by_cases hy : y ∈ K
  · obtain ⟨γ, hγ0, hγ⟩ := hloc (δ / 2) hδ2 y hy
    rw [abs_of_pos (half_pos hδ)] at hγ
    exact ⟨γ, hγ0, hγ⟩
  · exact ⟨fun _ ↦ y, rfl, (isMIntegralCurve_const (hvK y hy)).isMIntegralCurveOn _⟩

/-- **F4: the global flow of a compactly supported field is continuous.** If `v` is a compactly
supported `C¹` vector field on a Hausdorff boundaryless manifold modelled on a Banach space and
every `φ · x` is a global integral curve of `v` starting at `x`, then `(t, x) ↦ φ t x` is
continuous.
Source: Lee, Introduction to Smooth Manifolds, 2nd ed. (2012), Ch. 9, Theorem 9.12 (fundamental
theorem on flows, continuity of the flow) and Theorem 9.16; citation not checked against the text;
`exists_pos_continuousAt_flow`, `continuousAt_flow_add`. -/
theorem continuous_flow_of_compactSupport
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
    [BoundarylessManifold I M] {v : (x : M) → TangentSpace I x}
    (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (hsupp : ∃ K : Set M, IsCompact K ∧ ∀ x ∉ K, v x = 0)
    {φ : ℝ → M → M} (hφ : ∀ x, φ 0 x = x ∧ IsMIntegralCurve (fun t ↦ φ t x) v) :
    Continuous (fun p : ℝ × M ↦ φ p.1 p.2) := by
  obtain ⟨δ, hδ, hloc⟩ := exists_pos_continuousAt_flow hv hsupp hφ
  -- continuity at every `(n * a, x)` with `|a| < δ`, by induction on `n` with F3
  have hmul : ∀ a : ℝ, |a| < δ → ∀ n : ℕ, ∀ x : M,
      ContinuousAt (fun p : ℝ × M ↦ φ p.1 p.2) ((n : ℝ) * a, x) := by
    intro a ha n
    induction n with
    | zero =>
      intro x
      have h0 : |(0 : ℝ)| < δ := by rwa [abs_zero]
      simpa only [Nat.cast_zero, zero_mul] using hloc 0 h0 x
    | succ n ih =>
      intro x
      have e : ((n + 1 : ℕ) : ℝ) * a = (n : ℝ) * a + a := by push_cast; ring
      rw [e]
      exact continuousAt_flow_add hv hφ ih (hloc a ha) x
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (|p.1| / δ)
  have hnpos : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg (abs_nonneg _) hδ.le) hn
  have hn' : |p.1| < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hn
  have ha : |p.1 / n| < δ := by
    rw [abs_div, abs_of_pos hnpos, div_lt_iff₀ hnpos]
    calc |p.1| < (n : ℝ) * δ := hn'
      _ = δ * n := mul_comm _ _
  have e : (n : ℝ) * (p.1 / n) = p.1 := mul_div_cancel₀ _ hnpos.ne'
  have hp := hmul _ ha n p.2
  rwa [e] at hp

end HodgeLean.Foundations.Library.Families.EhresmannFlow
