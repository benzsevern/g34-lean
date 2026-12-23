module

public import HodgeLean.Foundations.Program.LimitMixedHodgeBorOrbit

@[expose] public section

/-!
# Limits of periodic holomorphic maps `ℍ → ℍ` lie in `ℍ`

Track E1, stage LMHS. Let `f : ℍ → ℍ` be holomorphic and periodic,
`f(z + m) = f(z)` with `m > 0`, and suppose `f(z) → ℓ` as `Im z → ∞`. Then `Im ℓ > 0`
(`e1bor2_im_pos_of_periodic`).

In the variable `q = e^{2πiz/m}`, `f` is a holomorphic function `G` on the punctured unit disc,
bounded near `0`, so `G` extends holomorphically to `0` with `G(0) = ℓ` (Riemann's removable
singularity theorem, Mathlib's `Function.Periodic.differentiableAt_cuspFunction_zero`). If
`Im ℓ ≤ 0`, then `|e^{iG}| = e^{-Im G}` has a strict local maximum at `0`, against the maximum
modulus principle (`Complex.norm_eventually_eq_of_isLocalMax`).

This is the positivity input of the limiting polarization in weight one: applied to the Siegel
functions `z ↦ Q(v, π_{Φ(z)} v)` of the period map for real `v ∈ ker N`.
-/

noncomputable section

open Filter Topology Set Function
open scoped UpperHalfPlane Manifold Real

namespace HodgeLean.Foundations.Program

section Positive

variable {f : ℍ → ℍ} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z ↦ (f z : ℂ)))
include hf

/-- **Limits of periodic holomorphic self-maps of `ℍ` stay in `ℍ`.** If `f : ℍ → ℍ` is
holomorphic, `f(z + m) = f(z)` for some `m > 0`, and `f(z) → ℓ` as `Im z → ∞`, then `Im ℓ > 0`.
Source: Ahlfors, *Complex Analysis*, 3rd ed., ch. 4, §3.3 (removable singularities) and §3.5
(the maximum principle); Mathlib `Function.Periodic.cuspFunction`. -/
theorem e1bor2_im_pos_of_periodic {m : ℝ} (hm : 0 < m) (hper : ∀ z : ℍ, f (m +ᵥ z) = f z)
    {ℓ : ℂ} (hℓ : Tendsto (fun z ↦ (f z : ℂ)) UpperHalfPlane.atImInfty (𝓝 ℓ)) : 0 < ℓ.im := by
  set F := e1bor_ext fun z ↦ (f z : ℂ) with hF
  have hFper : Periodic F m := by
    intro w
    by_cases hw : 0 < w.im
    · have hw' : 0 < (w + m).im := by simpa using hw
      rw [hF, e1bor_ext_coe' hw', e1bor_ext_coe' hw]
      have : (⟨w + m, hw'⟩ : ℍ) = m +ᵥ (⟨w, hw⟩ : ℍ) := by
        ext; simp [UpperHalfPlane.coe_vadd, add_comm]
      rw [this, hper]
    · have hw' : ¬ 0 < (w + m).im := by simpa using hw
      rw [hF, e1bor_ext_of_im_nonpos _ (not_lt.mp hw'), e1bor_ext_of_im_nonpos _ (not_lt.mp hw)]
  have hhol : ∀ᶠ w in comap Complex.im atTop, DifferentiableAt ℂ F w := by
    filter_upwards [e1bor_eventually_im_ge 1] with w hw
    exact e1bor_ext_differentiableAt hf (by linarith)
  have hFt : Tendsto F (comap Complex.im atTop) (𝓝 ℓ) := by
    rw [Metric.tendsto_nhds] at hℓ ⊢
    intro ε hε
    obtain ⟨A, hA⟩ := (UpperHalfPlane.atImInfty_mem _).mp (hℓ ε hε)
    filter_upwards [e1bor_eventually_im_ge (max A 1)] with w hw
    have hw0 : 0 < w.im := by linarith [le_max_right A 1]
    rw [hF, e1bor_ext_coe' hw0]
    exact hA ⟨w, hw0⟩ ((le_max_left _ _).trans hw)
  have hbd : BoundedAtFilter (comap Complex.im atTop) F := hFt.isBigO_one ℝ
  set G := Periodic.cuspFunction m F
  have hG0 : G 0 = ℓ := by
    have : (comap Complex.im atTop).NeBot :=
      comap_neBot fun t ht ↦ by
        obtain ⟨a, ha⟩ := mem_atTop_sets.mp ht
        exact ⟨⟨0, a⟩, ha a le_rfl⟩
    exact tendsto_nhds_unique (Periodic.tendsto_at_I_inf hm hFper hhol hbd) hFt
  have hGd0 : DifferentiableAt ℂ G 0 :=
    Periodic.differentiableAt_cuspFunction_zero hm hFper hhol hbd
  -- on the punctured disc, `G` is holomorphic with positive imaginary part
  have hpunct : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 →
      DifferentiableAt ℂ G q ∧ 0 < (G q).im := by
    intro q hq0 hq1
    have him : 0 < (Periodic.invQParam m q).im := by
      rw [Periodic.im_invQParam]
      have hlog : Real.log ‖q‖ < 0 := Real.log_neg (norm_pos_iff.mpr hq0) hq1
      have : 0 < m / (2 * π) := by positivity
      rw [neg_div, neg_mul]
      exact neg_pos.mpr (mul_neg_of_pos_of_neg this hlog)
    refine ⟨?_, ?_⟩
    · rw [← Periodic.qParam_right_inv hm.ne' hq0]
      exact Periodic.differentiableAt_cuspFunction hm.ne' hFper
        (e1bor_ext_differentiableAt hf him)
    · change 0 < (Periodic.cuspFunction m F q).im
      rw [Periodic.cuspFunction_eq_of_nonzero _ _ hq0, hF, e1bor_ext_coe' him]
      exact (f _).im_pos
  by_contra hneg
  push Not at hneg
  set H : ℂ → ℂ := fun q ↦ Complex.exp (Complex.I * G q)
  have hnorm : ∀ q, ‖H q‖ = Real.exp (-(G q).im) := by
    intro q
    simp [H, Complex.norm_exp, Complex.mul_re]
  have hball : ∀ᶠ q in 𝓝 (0 : ℂ), ‖q‖ < 1 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with q hq
    simpa using hq
  have hdiff : ∀ᶠ q in 𝓝 (0 : ℂ), DifferentiableAt ℂ H q := by
    filter_upwards [hball] with q hq
    have : DifferentiableAt ℂ G q := by
      by_cases hq0 : q = 0
      · rw [hq0]; exact hGd0
      · exact (hpunct q hq0 hq).1
    exact (this.const_mul _).cexp
  have hmax : IsLocalMax (norm ∘ H) 0 := by
    filter_upwards [hball] with q hq
    simp only [comp_apply, hnorm]
    by_cases hq0 : q = 0
    · rw [hq0]
    · rw [hG0] at *
      exact Real.exp_le_exp.mpr (by linarith [(hpunct q hq0 hq).2])
  have hconst := Complex.norm_eventually_eq_of_isLocalMax hdiff hmax
  obtain ⟨q, ⟨hqc, hq1⟩, hq0⟩ :=
    ((hconst.and hball).filter_mono nhdsWithin_le_nhds |>.and self_mem_nhdsWithin).exists
      (f := 𝓝[≠] (0 : ℂ))
  have hpos := (hpunct q hq0 hq1).2
  rw [hnorm, hnorm, hG0] at hqc
  have := Real.exp_injective hqc
  linarith
