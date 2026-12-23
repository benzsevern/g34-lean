module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# Track D1b: the Ahlfors lemma on the upper half-plane

A nonnegative `C²` function `λ` on `ℍ` with `c λ ≤ Δ log λ` wherever `λ > 0` satisfies
`λ ≤ 2 / (c y²)`. On a disc `|w - a| < R` in `ℍ`, the function `λ (R² - |w - a|²)²` attains its
maximum on the closed disc at an interior point where `λ > 0`; there `log λ + 2 log (R² - |w - a|²)`
has a local maximum, so its Laplacian is `≤ 0`, while `Δ 2 log(R² - |w - a|²) = -8R² / (R² - |w - a|²)²`.
This bounds `λ` by the Poincaré metric `(2/c) 4R²/(R² - |w - a|²)²` of the disc. Discs of radius
`R → ∞` tangent to `{Im w = ε}`, and then `ε → 0`, give the bound on `ℍ`.
-/

noncomputable section

open Set Filter Topology Laplacian InnerProductSpace

namespace HodgeLean.Foundations.Program

/-! ### The second derivative at a local maximum -/

/-- At a local maximum the second derivative is `≤ 0`.
Source: Rudin, *Principles of Mathematical Analysis*, Theorem 5.8 and Exercise 5.16 (second
derivative test). -/
theorem PeriodDomainGeometryDist_deriv2_nonpos {g : ℝ → ℝ} {x : ℝ} (hmax : IsLocalMax g x)
    (hc : ContinuousAt g x) : deriv (deriv g) x ≤ 0 := by
  by_contra h
  have h' : deriv (deriv g) x > 0 := lt_of_not_ge h
  have hmin := isLocalMin_of_deriv_deriv_pos h' hmax.deriv_eq_zero hc
  have hconst : g =ᶠ[𝓝 x] fun _ ↦ g x := by
    filter_upwards [hmin, hmax] with y h1 h2
    exact le_antisymm h2 h1
  have hd : deriv g =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [hconst.eventuallyEq_nhds] with y hy
    rw [hy.deriv_eq, deriv_const]
  rw [hd.deriv_eq, deriv_const] at h'
  exact lt_irrefl _ h'

/-- The second derivative along the line `t ↦ z + t v`.
Source: Dieudonné, *Foundations of Modern Analysis*, (8.12.4) (second derivatives along
lines). -/
theorem PeriodDomainGeometryDist_iteratedFDeriv_line {f : ℂ → ℝ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) (v : ℂ) :
    iteratedFDeriv ℝ 2 f z ![v, v] = deriv (deriv (fun t : ℝ ↦ f (z + t • v))) 0 := by
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hline (t : ℝ) : HasDerivAt (fun t : ℝ ↦ z + t • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add z
  have hcont : Tendsto (fun t : ℝ ↦ z + t • v) (𝓝 0) (𝓝 z) := by
    have : Continuous (fun t : ℝ ↦ z + t • v) := by fun_prop
    simpa using this.tendsto 0
  have hev : deriv (fun t ↦ f (z + t • v)) =ᶠ[𝓝 (0 : ℝ)]
      fun t ↦ fderiv ℝ f (z + t • v) v := by
    filter_upwards [hcont.eventually (hf.eventually (by simp))] with t ht
    exact ((ht.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hline t)).deriv
  rw [hev.deriv_eq]
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h2 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ f (z + t • v)) (fderiv ℝ (fderiv ℝ f) z v) 0 := by
    exact hfd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hline 0) (by simp)
  have h3 := h2.clm_apply (hasDerivAt_const (0 : ℝ) v)
  simp only [map_zero, add_zero] at h3
  exact h3.deriv.symm

/-- At a local maximum of a `C²` function on `ℂ`, the Laplacian is `≤ 0`.
Source: Gilbarg--Trudinger, *Elliptic Partial Differential Equations of Second Order*, §3.1
(weak maximum principle). -/
theorem PeriodDomainGeometryDist_laplacian_nonpos {φ : ℂ → ℝ} {w : ℂ} (hφ : ContDiffAt ℝ 2 φ w)
    (hmax : IsLocalMax φ w) : Δ φ w ≤ 0 := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only
  rw [PeriodDomainGeometryDist_iteratedFDeriv_line hφ 1,
    PeriodDomainGeometryDist_iteratedFDeriv_line hφ Complex.I]
  have key (v : ℂ) : deriv (deriv (fun t : ℝ ↦ φ (w + t • v))) 0 ≤ 0 := by
    have hc : ContinuousAt (fun t : ℝ ↦ w + t • v) 0 := by fun_prop
    have hmax' : IsLocalMax φ (w + (0 : ℝ) • v) := by rw [zero_smul, add_zero]; exact hmax
    have hφc : ContinuousAt φ (w + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]; exact hφ.continuousAt
    exact PeriodDomainGeometryDist_deriv2_nonpos
      (IsLocalMax.comp_continuous (g := fun t : ℝ ↦ w + t • v) (b := 0) hmax' hc)
      (ContinuousAt.comp (g := φ) (f := fun t : ℝ ↦ w + t • v) (x := 0) hφc hc)
  linarith [key 1, key Complex.I]

/-! ### The Poincaré metric of a disc -/

/-- `R² - |w - a|²` in coordinates. -/
def PeriodDomainGeometryDist_g (a : ℂ) (R : ℝ) (w : ℂ) : ℝ :=
  R ^ 2 - ((w.re - a.re) ^ 2 + (w.im - a.im) ^ 2)

theorem PeriodDomainGeometryDist_g_contDiff (a : ℂ) (R : ℝ) :
    ContDiff ℝ 2 (PeriodDomainGeometryDist_g a R) := by
  have hre : ContDiff ℝ 2 (fun w : ℂ ↦ w.re) := Complex.reCLM.contDiff
  have him : ContDiff ℝ 2 (fun w : ℂ ↦ w.im) := Complex.imCLM.contDiff
  unfold PeriodDomainGeometryDist_g
  exact contDiff_const.sub (((hre.sub contDiff_const).pow 2).add ((him.sub contDiff_const).pow 2))

/-- `(2 log q)''(0)` for `q(t) = A - (t + b)²`. -/
theorem PeriodDomainGeometryDist_deriv2_log (A b : ℝ) (h : 0 < A - b ^ 2) :
    deriv (deriv (fun t : ℝ ↦ 2 * Real.log (A - (t + b) ^ 2))) 0 =
      2 * (-2 * (A - b ^ 2) - 4 * b ^ 2) / (A - b ^ 2) ^ 2 := by
  have hq (t : ℝ) : HasDerivAt (fun t : ℝ ↦ A - (t + b) ^ 2) (-(2 * (t + b))) t := by
    have h1 := (hasDerivAt_id t).add_const b
    have := (h1.mul h1).const_sub A
    convert this using 1
    · funext x; simp [sq]
    · simp; ring
  have hcont : Continuous (fun t : ℝ ↦ A - (t + b) ^ 2) := by fun_prop
  have hev : deriv (fun t : ℝ ↦ 2 * Real.log (A - (t + b) ^ 2)) =ᶠ[𝓝 (0 : ℝ)]
      fun t ↦ 2 * (-(2 * (t + b)) / (A - (t + b) ^ 2)) := by
    have : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < A - (t + b) ^ 2 :=
      hcont.continuousAt.eventually (lt_mem_nhds (by simpa using h))
    filter_upwards [this] with t ht
    exact (((hq t).log ht.ne').const_mul 2).deriv
  rw [hev.deriv_eq]
  have hD : HasDerivAt (fun t : ℝ ↦ 2 * (-(2 * (t + b)) / (A - (t + b) ^ 2)))
      (2 * (((-(2 * 1)) * (A - (0 + b) ^ 2) - (-(2 * (0 + b))) * (-(2 * (0 + b)))) /
        (A - (0 + b) ^ 2) ^ 2)) 0 := by
    have hn : HasDerivAt (fun t : ℝ ↦ -(2 * (t + b))) (-(2 * 1)) 0 :=
      (((hasDerivAt_id (0 : ℝ)).add_const b).const_mul 2).neg
    exact (hn.div (hq 0) (by simpa using h.ne')).const_mul 2
  rw [hD.deriv]
  have hne : A - b ^ 2 ≠ 0 := h.ne'
  simp only [zero_add]
  field_simp
  ring

/-- `Δ (2 log(R² - |w - a|²)) = -8R² / (R² - |w - a|²)²`.
Source: Ahlfors, *Conformal Invariants* (1973), §1-5 (curvature of the Poincaré metric). -/
theorem PeriodDomainGeometryDist_laplacian_log_g {a w : ℂ} {R : ℝ}
    (hg : 0 < PeriodDomainGeometryDist_g a R w) :
    Δ (fun w ↦ 2 * Real.log (PeriodDomainGeometryDist_g a R w)) w =
      -8 * R ^ 2 / PeriodDomainGeometryDist_g a R w ^ 2 := by
  have hcd : ContDiffAt ℝ 2 (fun w ↦ 2 * Real.log (PeriodDomainGeometryDist_g a R w)) w :=
    contDiffAt_const.mul (((PeriodDomainGeometryDist_g_contDiff a R).contDiffAt).log hg.ne')
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only
  rw [PeriodDomainGeometryDist_iteratedFDeriv_line hcd 1,
    PeriodDomainGeometryDist_iteratedFDeriv_line hcd Complex.I]
  set b₁ := w.re - a.re
  set b₂ := w.im - a.im
  have e1 : (fun t : ℝ ↦ 2 * Real.log (PeriodDomainGeometryDist_g a R (w + t • (1 : ℂ)))) =
      fun t ↦ 2 * Real.log ((R ^ 2 - b₂ ^ 2) - (t + b₁) ^ 2) := by
    funext t
    simp only [PeriodDomainGeometryDist_g, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
      Complex.one_im, b₁, b₂]
    ring_nf
  have e2 : (fun t : ℝ ↦ 2 * Real.log (PeriodDomainGeometryDist_g a R (w + t • Complex.I))) =
      fun t ↦ 2 * Real.log ((R ^ 2 - b₁ ^ 2) - (t + b₂) ^ 2) := by
    funext t
    simp only [PeriodDomainGeometryDist_g, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, b₁, b₂]
    ring_nf
  have hgw : PeriodDomainGeometryDist_g a R w = R ^ 2 - (b₁ ^ 2 + b₂ ^ 2) := rfl
  rw [hgw] at hg ⊢
  rw [e1, e2, PeriodDomainGeometryDist_deriv2_log _ _ (by linarith),
    PeriodDomainGeometryDist_deriv2_log _ _ (by linarith)]
  have hne : R ^ 2 - (b₁ ^ 2 + b₂ ^ 2) ≠ 0 := hg.ne'
  rw [show R ^ 2 - b₂ ^ 2 - b₁ ^ 2 = R ^ 2 - (b₁ ^ 2 + b₂ ^ 2) by ring,
    show R ^ 2 - b₁ ^ 2 - b₂ ^ 2 = R ^ 2 - (b₁ ^ 2 + b₂ ^ 2) by ring]
  field_simp
  ring

/-- **Ahlfors on a disc.** On the closed disc `|w - a| ≤ R` inside `ℍ`,
`λ(w) (R² - |w - a|²)² ≤ 8R²/c`, i.e. `λ` is bounded by the Poincaré metric
`(2/c) 4R²/(R² - |w - a|²)²` of the disc.
Source: Ahlfors, *An extension of Schwarz's lemma*, Trans. AMS 43 (1938), 359--364;
Ahlfors, *Conformal Invariants* (1973), Theorem 1-7. -/
theorem PeriodDomainGeometryDist_ahlfors_disc {c : ℝ} (hc : 0 < c) (lam : ℂ → ℝ)
    (hreg : ContDiffOn ℝ 2 lam {z | 0 < z.im}) (hnn : ∀ z : ℂ, 0 < z.im → 0 ≤ lam z)
    (hcurv : ∀ z : ℂ, 0 < z.im → 0 < lam z → c * lam z ≤ Δ (fun w ↦ Real.log (lam w)) z)
    {a : ℂ} {R : ℝ} (hR : 0 < R) (ha : R < a.im) :
    ∀ w, 0 ≤ PeriodDomainGeometryDist_g a R w →
      lam w * PeriodDomainGeometryDist_g a R w ^ 2 ≤ 8 * R ^ 2 / c := by
  set g := PeriodDomainGeometryDist_g a R
  set K := {w : ℂ | 0 ≤ g w}
  have hgc : Continuous g := (PeriodDomainGeometryDist_g_contDiff a R).continuous
  have hKim : ∀ w ∈ K, 0 < w.im := by
    intro w hw
    have hw' : (w.re - a.re) ^ 2 + (w.im - a.im) ^ 2 ≤ R ^ 2 := by
      simpa [K, g, PeriodDomainGeometryDist_g] using hw
    by_contra hle
    have : R ^ 2 < (w.im - a.im) ^ 2 := by nlinarith [not_lt.mp hle]
    nlinarith [sq_nonneg (w.re - a.re)]
  have hK : IsCompact K := by
    refine (isCompact_closedBall a R).of_isClosed_subset (isClosed_le continuous_const hgc) ?_
    intro w hw
    have hw' : (w.re - a.re) ^ 2 + (w.im - a.im) ^ 2 ≤ R ^ 2 := by
      simpa [K, g, PeriodDomainGeometryDist_g] using hw
    rw [Metric.mem_closedBall, Complex.dist_eq_re_im]
    calc √((w.re - a.re) ^ 2 + (w.im - a.im) ^ 2) ≤ √(R ^ 2) := Real.sqrt_le_sqrt hw'
      _ = R := Real.sqrt_sq hR.le
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hlamc : ContinuousOn lam K := hreg.continuousOn.mono fun w hw ↦ hKim w hw
  set h : ℂ → ℝ := fun w ↦ lam w * g w ^ 2
  have hhc : ContinuousOn h K := hlamc.mul (hgc.continuousOn.pow 2)
  have haK : a ∈ K := by
    show 0 ≤ PeriodDomainGeometryDist_g a R a
    simp [PeriodDomainGeometryDist_g]; positivity
  obtain ⟨w₀, hw₀K, hmax⟩ := hK.exists_isMaxOn ⟨a, haK⟩ hhc
  intro w hw
  refine (hmax hw).trans ?_
  by_contra hlt
  have hlt' : 8 * R ^ 2 / c < h w₀ := lt_of_not_ge hlt
  have hpos : 0 < h w₀ := lt_trans (by positivity) hlt'
  have hg0 : 0 < g w₀ := by
    rcases (show 0 ≤ g w₀ from hw₀K).lt_or_eq with h1 | h1
    · exact h1
    · exfalso; simp only [h, ← h1] at hpos; simp at hpos
  have him : 0 < w₀.im := hKim w₀ hw₀K
  have hl0 : 0 < lam w₀ := by
    have := hnn w₀ him
    rcases this.lt_or_eq with h1 | h1
    · exact h1
    · exfalso; simp only [h, ← h1] at hpos; simp at hpos
  have hlamd : ContDiffAt ℝ 2 lam w₀ := hreg.contDiffAt (hopen.mem_nhds him)
  have hlog : ContDiffAt ℝ 2 (fun w ↦ Real.log (lam w)) w₀ := hlamd.log hl0.ne'
  have hlogg : ContDiffAt ℝ 2 (fun w ↦ 2 * Real.log (g w)) w₀ :=
    contDiffAt_const.mul (((PeriodDomainGeometryDist_g_contDiff a R).contDiffAt).log hg0.ne')
  set φ : ℂ → ℝ := (fun w ↦ Real.log (lam w)) + fun w ↦ 2 * Real.log (g w)
  have hφmax : IsLocalMax φ w₀ := by
    have e1 : ∀ᶠ w in 𝓝 w₀, 0 < lam w := hlamd.continuousAt.eventually (lt_mem_nhds hl0)
    have e2 : ∀ᶠ w in 𝓝 w₀, 0 < g w := hgc.continuousAt.eventually (lt_mem_nhds hg0)
    filter_upwards [e1, e2] with w hw1 hw2
    have hval (u : ℂ) (h1 : 0 < lam u) (h2 : 0 < g u) : φ u = Real.log (h u) := by
      simp only [φ, h, Pi.add_apply]
      rw [Real.log_mul h1.ne' (pow_ne_zero 2 h2.ne'), Real.log_pow]
      push_cast; ring
    rw [hval w hw1 hw2, hval w₀ hl0 hg0]
    exact Real.log_le_log (mul_pos hw1 (pow_pos hw2 2)) (hmax (show 0 ≤ g w from hw2.le))
  have hΔ := PeriodDomainGeometryDist_laplacian_nonpos (hlog.add hlogg) hφmax
  have hadd : Δ (fun x ↦ Real.log (lam x) + 2 * Real.log (g x)) w₀ =
      Δ (fun w ↦ Real.log (lam w)) w₀ + Δ (fun w ↦ 2 * Real.log (g w)) w₀ :=
    hlog.laplacian_add hlogg
  rw [hadd, PeriodDomainGeometryDist_laplacian_log_g hg0] at hΔ
  have hcw := hcurv w₀ him hl0
  have hg2 : 0 < g w₀ ^ 2 := pow_pos hg0 2
  have key : c * (lam w₀ * g w₀ ^ 2) ≤ 8 * R ^ 2 := by
    have : c * lam w₀ ≤ 8 * R ^ 2 / g w₀ ^ 2 := by
      have := hcw.trans (show Δ (fun w ↦ Real.log (lam w)) w₀ ≤ 8 * R ^ 2 / g w₀ ^ 2 by
        have e : -8 * R ^ 2 / g w₀ ^ 2 = -(8 * R ^ 2 / g w₀ ^ 2) := by ring
        linarith)
      exact this
    rw [le_div_iff₀ hg2] at this
    linarith
  have : h w₀ ≤ 8 * R ^ 2 / c := by
    rw [le_div_iff₀ hc]; simp only [h]; linarith
  linarith

/-- **The Ahlfors lemma on `ℍ`.** A nonnegative `C²` function with `c λ ≤ Δ log λ` where
`λ > 0` is bounded by `2/(c y²)`, the metric of curvature `-c` on `ℍ`.
Source: Ahlfors, *An extension of Schwarz's lemma*, Trans. AMS 43 (1938), 359--364;
Griffiths--Schmid, Acta Math. 123 (1969), §9. -/
theorem PeriodDomainGeometryDist_ahlfors {c : ℝ} (hc : 0 < c) (lam : ℂ → ℝ)
    (hreg : ContDiffOn ℝ 2 lam {z | 0 < z.im}) (hnn : ∀ z : ℂ, 0 < z.im → 0 ≤ lam z)
    (hcurv : ∀ z : ℂ, 0 < z.im → 0 < lam z → c * lam z ≤ Δ (fun w ↦ Real.log (lam w)) z) :
    ∀ z : ℂ, 0 < z.im → lam z ≤ 2 / (c * z.im ^ 2) := by
  intro z hz
  set y := z.im
  -- for `0 < d < y` and `k > 1`, the disc of radius `R = d k` centred at `z.re + i (R + y - d)`
  have hdisc (d : ℝ) (hd : 0 < d) (hdy : d < y) (k : ℝ) (hk : 1 < k) :
      lam z ≤ 2 / (c * d ^ 2) * (1 + 1 / (2 * k - 1)) ^ 2 := by
    set R := d * k
    have hR : 0 < R := by positivity
    set a : ℂ := ⟨z.re, R + y - d⟩
    have hga : PeriodDomainGeometryDist_g a R z = d ^ 2 * (2 * k - 1) := by
      simp only [PeriodDomainGeometryDist_g, a, R, y]; ring
    have h2k : 0 < 2 * k - 1 := by linarith
    have hgpos : 0 < PeriodDomainGeometryDist_g a R z := by rw [hga]; positivity
    have := PeriodDomainGeometryDist_ahlfors_disc hc lam hreg hnn hcurv hR
      (show R < a.im by simp only [a]; linarith) z hgpos.le
    rw [hga] at this
    have hpos : 0 < (d ^ 2 * (2 * k - 1)) ^ 2 := by positivity
    rw [← le_div_iff₀ hpos] at this
    refine this.trans (le_of_eq ?_)
    simp only [R]
    have hne : 2 * k - 1 ≠ 0 := h2k.ne'
    have hd0 : d ≠ 0 := hd.ne'
    have hc0 : c ≠ 0 := hc.ne'
    rw [show 1 + 1 / (2 * k - 1) = 2 * k / (2 * k - 1) by field_simp; ring]
    field_simp
    ring
  -- `k → ∞`
  have hstep (d : ℝ) (hd : 0 < d) (hdy : d < y) : lam z ≤ 2 / (c * d ^ 2) := by
    have ht : Tendsto (fun k : ℝ ↦ 2 / (c * d ^ 2) * (1 + 1 / (2 * k - 1)) ^ 2) atTop
        (𝓝 (2 / (c * d ^ 2) * (1 + 0) ^ 2)) := by
      have h1 : Tendsto (fun k : ℝ ↦ 2 * k - 1) atTop atTop :=
        tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop two_pos)
      have h2 : Tendsto (fun k : ℝ ↦ 1 / (2 * k - 1)) atTop (𝓝 0) := by
        simp only [one_div]
        exact h1.inv_tendsto_atTop
      exact tendsto_const_nhds.mul ((tendsto_const_nhds.add h2).pow 2)
    have := ge_of_tendsto ht (eventually_gt_atTop 1 |>.mono fun k hk ↦ hdisc d hd hdy k hk)
    simpa using this
  -- `d → y`
  have hcont : ContinuousAt (fun d : ℝ ↦ 2 / (c * d ^ 2)) y := by
    have : c * y ^ 2 ≠ 0 := by positivity
    fun_prop (disch := assumption)
  have ht : Tendsto (fun d : ℝ ↦ 2 / (c * d ^ 2)) (𝓝[<] y) (𝓝 (2 / (c * y ^ 2))) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT hz] with d hd
  exact hstep d hd.1 hd.2

end HodgeLean.Foundations.Program
