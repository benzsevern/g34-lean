module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

/-!
# Track D1b: hyperbolic geodesics in the upper half-plane

For `z₁, z₂ ∈ ℍ` we construct a smooth curve from `z₁` to `z₂` in `ℍ` whose hyperbolic length
`∫ |c'(t)| / Im c(t) dt` equals Mathlib's distance `dist z₁ z₂`. When `Re z₁ = Re z₂` it is the
vertical segment `x + i exp((1 - t) log y₁ + t log y₂)`. Otherwise `z ↦ -1/(z - q)`, with `q`
the right end point on `ℝ` of the geodesic circle through `z₁, z₂`, is an isometry of `ℍ`
sending both points to one vertical line, and the curve is the pull-back of the vertical
segment there.
-/

noncomputable section

open Set Complex
open scoped UpperHalfPlane

namespace HodgeLean.Foundations.Program

/-- The vertical path `s + i exp((1 - t) ℓ₀ + t ℓ₁)`.
Source: Beardon, *The Geometry of Discrete Groups* (1983), §7.2 (geodesics of `ℍ`). -/
def PeriodDomainGeometryDist_vert (s ℓ₀ ℓ₁ : ℝ) (t : ℝ) : ℂ :=
  (s : ℂ) + (Real.exp ((1 - t) * ℓ₀ + t * ℓ₁) : ℂ) * I

theorem PeriodDomainGeometryDist_vert_hasDerivAt (s ℓ₀ ℓ₁ t : ℝ) :
    HasDerivAt (PeriodDomainGeometryDist_vert s ℓ₀ ℓ₁)
      ((Real.exp ((1 - t) * ℓ₀ + t * ℓ₁) * (ℓ₁ - ℓ₀) : ℝ) * I) t := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) * ℓ₀ + t * ℓ₁) (ℓ₁ - ℓ₀) t := by
    have h := ((hasDerivAt_id t).mul_const (ℓ₁ - ℓ₀)).const_add ℓ₀
    have he : (fun t : ℝ ↦ (1 - t) * ℓ₀ + t * ℓ₁) = fun x ↦ ℓ₀ + id x * (ℓ₁ - ℓ₀) := by
      funext x; simp only [id]; ring
    rw [he]
    simpa using h
  have h2 := (h1.exp.ofReal_comp).mul_const I |>.const_add (s : ℂ)
  exact h2.congr_deriv (by push_cast; ring)

theorem PeriodDomainGeometryDist_vert_im (s ℓ₀ ℓ₁ t : ℝ) :
    (PeriodDomainGeometryDist_vert s ℓ₀ ℓ₁ t).im = Real.exp ((1 - t) * ℓ₀ + t * ℓ₁) := by
  rw [PeriodDomainGeometryDist_vert, add_im, ofReal_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]
  ring

theorem PeriodDomainGeometryDist_vert_ne_zero (s ℓ₀ ℓ₁ t : ℝ) :
    PeriodDomainGeometryDist_vert s ℓ₀ ℓ₁ t ≠ 0 := by
  intro h
  have := PeriodDomainGeometryDist_vert_im s ℓ₀ ℓ₁ t
  rw [h, zero_im] at this
  exact (Real.exp_pos _).ne this

theorem PeriodDomainGeometryDist_vert_contDiff (s ℓ₀ ℓ₁ : ℝ) :
    ContDiff ℝ 1 (PeriodDomainGeometryDist_vert s ℓ₀ ℓ₁) := by
  unfold PeriodDomainGeometryDist_vert
  refine contDiff_const.add (ContDiff.mul ?_ contDiff_const)
  exact ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (by fun_prop))

/-- The inversion `z ↦ -1/(z - q)` of `ℍ`, for real `q`.
Source: Beardon, *The Geometry of Discrete Groups* (1983), §7.1. -/
def PeriodDomainGeometryDist_inv (q : ℝ) (z : ℍ) : ℍ :=
  ⟨-((z : ℂ) - q)⁻¹, by
    have hz : ((z : ℂ) - q) ≠ 0 := by
      intro h; have := congrArg Complex.im h; simp at this; exact z.im_pos.ne' this
    simp only [neg_im, inv_im, neg_div, neg_neg, sub_im, ofReal_im, sub_zero]
    exact div_pos z.im_pos (normSq_pos.mpr hz)⟩

theorem PeriodDomainGeometryDist_inv_coe (q : ℝ) (z : ℍ) :
    (PeriodDomainGeometryDist_inv q z : ℂ) = -((z : ℂ) - q)⁻¹ := rfl

theorem PeriodDomainGeometryDist_sub_ne_zero (q : ℝ) (z : ℍ) : ((z : ℂ) - q) ≠ 0 := by
  intro h; have := congrArg Complex.im h; simp at this; exact z.im_pos.ne' this

/-- The inversion `z ↦ -1/(z - q)` is an isometry of `ℍ`.
Source: Beardon, *The Geometry of Discrete Groups* (1983), §7.2, Theorem 7.2.1. -/
theorem PeriodDomainGeometryDist_dist_inv (q : ℝ) (z w : ℍ) :
    dist (PeriodDomainGeometryDist_inv q z) (PeriodDomainGeometryDist_inv q w) = dist z w := by
  have hz := PeriodDomainGeometryDist_sub_ne_zero q z
  have hw := PeriodDomainGeometryDist_sub_ne_zero q w
  rw [UpperHalfPlane.dist_eq, UpperHalfPlane.dist_eq]
  congr 2
  have hA : 0 < ‖(z : ℂ) - q‖ := norm_pos_iff.mpr hz
  have hB : 0 < ‖(w : ℂ) - q‖ := norm_pos_iff.mpr hw
  have him (u : ℍ) (hu : ((u : ℂ) - q) ≠ 0) :
      (PeriodDomainGeometryDist_inv q u).im = u.im / ‖(u : ℂ) - q‖ ^ 2 := by
    change (-((u : ℂ) - q)⁻¹).im = _
    rw [← normSq_eq_norm_sq]
    simp [neg_div]
  have hdiff : (PeriodDomainGeometryDist_inv q z : ℂ) - PeriodDomainGeometryDist_inv q w =
      ((z : ℂ) - w) / (((z : ℂ) - q) * ((w : ℂ) - q)) := by
    rw [PeriodDomainGeometryDist_inv_coe, PeriodDomainGeometryDist_inv_coe]
    field_simp
    ring
  rw [Complex.dist_eq, Complex.dist_eq, hdiff, him z hz, him w hw, norm_div, norm_mul]
  have hs : √(z.im / ‖(z : ℂ) - q‖ ^ 2 * (w.im / ‖(w : ℂ) - q‖ ^ 2)) =
      √(z.im * w.im) / (‖(z : ℂ) - q‖ * ‖(w : ℂ) - q‖) := by
    rw [show z.im / ‖(z : ℂ) - q‖ ^ 2 * (w.im / ‖(w : ℂ) - q‖ ^ 2) =
      (z.im * w.im) / (‖(z : ℂ) - q‖ * ‖(w : ℂ) - q‖) ^ 2 by ring,
      Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  rw [hs]
  have : 0 < √(z.im * w.im) := Real.sqrt_pos.mpr (mul_pos z.im_pos w.im_pos)
  field_simp

/-- The real part of `-1/(z - q)` is constant on the circle `|z - p| = r`, `q = p + r`.
Source: Beardon, *The Geometry of Discrete Groups* (1983), §7.2. -/
theorem PeriodDomainGeometryDist_inv_re (p r : ℝ) (hr : 0 < r) (z : ℍ)
    (hz : (z.re - p) ^ 2 + z.im ^ 2 = r ^ 2) :
    (PeriodDomainGeometryDist_inv (p + r) z).re = 1 / (2 * r) := by
  rw [show (PeriodDomainGeometryDist_inv (p + r) z).re = (-((z : ℂ) - (p + r : ℝ))⁻¹).re
    from rfl]
  simp only [neg_re, inv_re, sub_re, ofReal_re, normSq_apply, sub_im, ofReal_im, sub_zero,
    UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  have hy := z.im_pos
  have hD : (z.re - (p + r)) * (z.re - (p + r)) + z.im * z.im = 2 * r * (p + r - z.re) := by
    nlinarith [hz]
  rw [hD]
  have hpos : 0 < p + r - z.re := by
    have : 0 < (z.re - (p + r)) * (z.re - (p + r)) + z.im * z.im := by
      nlinarith [mul_self_nonneg (z.re - (p + r)), mul_pos hy hy]
    rw [hD] at this
    exact pos_of_mul_pos_right this (by positivity)
  field_simp
  ring

/-- A curve `c` with `c' = v'/v²`, `c = q - 1/v` for the vertical path `v`. -/
theorem PeriodDomainGeometryDist_invVert_hasDerivAt (q s ℓ₀ ℓ₁ t : ℝ) :
    HasDerivAt (fun t ↦ (q : ℂ) - (PeriodDomainGeometryDist_vert s ℓ₀ ℓ₁ t)⁻¹)
      (((Real.exp ((1 - t) * ℓ₀ + t * ℓ₁) * (ℓ₁ - ℓ₀) : ℝ) * I) /
        (PeriodDomainGeometryDist_vert s ℓ₀ ℓ₁ t) ^ 2) t := by
  have h := (PeriodDomainGeometryDist_vert_hasDerivAt s ℓ₀ ℓ₁ t).inv
    (PeriodDomainGeometryDist_vert_ne_zero s ℓ₀ ℓ₁ t)
  convert h.const_sub (q : ℂ) using 1
  ring

/-- Hyperbolic geodesics: a `C¹` curve in `ℍ` from `z₁` to `z₂` of hyperbolic length
`dist z₁ z₂`.
Source: Beardon, *The Geometry of Discrete Groups* (1983), §7.2; Katok, *Fuchsian Groups*
(1992), Theorem 1.2.2. -/
theorem PeriodDomainGeometryDist_exists_geodesic (z₁ z₂ : ℍ) :
    ∃ c : ℝ → ℂ, ContDiffOn ℝ 1 c (Icc 0 1) ∧ c 0 = z₁ ∧ c 1 = z₂ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 < (c t).im) ∧
      ∫ t in (0 : ℝ)..1, ‖derivWithin c (Icc 0 1) t‖ / (c t).im = dist z₁ z₂ := by
  -- the integral of a constant density
  have hint (c : ℝ → ℂ) (c' : ℝ → ℂ) (L : ℝ) (hc : ∀ t, HasDerivAt c (c' t) t)
      (hL : ∀ t, ‖c' t‖ / (c t).im = L) :
      ∫ t in (0 : ℝ)..1, ‖derivWithin c (Icc 0 1) t‖ / (c t).im = L := by
    have : ∀ t ∈ uIcc (0 : ℝ) 1, ‖derivWithin c (Icc 0 1) t‖ / (c t).im = L := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      rw [(hc t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht), hL t]
    rw [intervalIntegral.integral_congr this]
    simp
  by_cases hre : z₁.re = z₂.re
  · set ℓ₀ := Real.log z₁.im
    set ℓ₁ := Real.log z₂.im
    set v := PeriodDomainGeometryDist_vert z₁.re ℓ₀ ℓ₁
    refine ⟨v, (PeriodDomainGeometryDist_vert_contDiff _ _ _).contDiffOn, ?_, ?_, ?_, ?_⟩
    · apply Complex.ext <;> simp [v, PeriodDomainGeometryDist_vert, ℓ₀, Real.exp_log z₁.im_pos]
    · apply Complex.ext <;> simp [v, PeriodDomainGeometryDist_vert, ℓ₁, Real.exp_log z₂.im_pos,
        hre]
    · intro t _
      rw [PeriodDomainGeometryDist_vert_im]
      exact Real.exp_pos _
    · rw [hint v _ |ℓ₁ - ℓ₀| (PeriodDomainGeometryDist_vert_hasDerivAt _ _ _) ?_,
        UpperHalfPlane.dist_of_re_eq hre, Real.dist_eq, abs_sub_comm]
      intro t
      rw [PeriodDomainGeometryDist_vert_im, norm_mul, Complex.norm_real, Complex.norm_I,
        mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      field_simp
  · -- the geodesic circle through `z₁, z₂` has centre `p` and radius `r`
    have hx : z₂.re - z₁.re ≠ 0 := sub_ne_zero.mpr (Ne.symm hre)
    set p := (z₂.re ^ 2 + z₂.im ^ 2 - z₁.re ^ 2 - z₁.im ^ 2) / (2 * (z₂.re - z₁.re))
    set r := √((z₁.re - p) ^ 2 + z₁.im ^ 2)
    have hr : 0 < r := Real.sqrt_pos.mpr (by nlinarith [z₁.im_pos])
    have hc₁ : (z₁.re - p) ^ 2 + z₁.im ^ 2 = r ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
    have hc₂ : (z₂.re - p) ^ 2 + z₂.im ^ 2 = r ^ 2 := by
      rw [← hc₁]
      have hp : p * (2 * (z₂.re - z₁.re)) = z₂.re ^ 2 + z₂.im ^ 2 - z₁.re ^ 2 - z₁.im ^ 2 := by
        simp only [p]; field_simp
      nlinarith [hp]
    set q := p + r
    set w₁ := PeriodDomainGeometryDist_inv q z₁
    set w₂ := PeriodDomainGeometryDist_inv q z₂
    have hw : w₁.re = w₂.re := by
      simp only [w₁, w₂, q]
      rw [PeriodDomainGeometryDist_inv_re p r hr z₁ hc₁, PeriodDomainGeometryDist_inv_re p r hr z₂ hc₂]
    set ℓ₀ := Real.log w₁.im
    set ℓ₁ := Real.log w₂.im
    set v := PeriodDomainGeometryDist_vert w₁.re ℓ₀ ℓ₁
    have hv0 : v 0 = w₁ := by
      apply Complex.ext <;> simp [v, PeriodDomainGeometryDist_vert, ℓ₀, Real.exp_log w₁.im_pos]
    have hv1 : v 1 = w₂ := by
      apply Complex.ext <;> simp [v, PeriodDomainGeometryDist_vert, ℓ₁, Real.exp_log w₂.im_pos, hw]
    have hback (z : ℍ) : (q : ℂ) - ((PeriodDomainGeometryDist_inv q z : ℂ))⁻¹ = z := by
      rw [PeriodDomainGeometryDist_inv_coe, inv_neg, inv_inv]; ring
    set c : ℝ → ℂ := fun t ↦ (q : ℂ) - (v t)⁻¹
    have him (t : ℝ) : (c t).im = (v t).im / ‖v t‖ ^ 2 := by
      simp only [c, sub_im, ofReal_im, inv_im, zero_sub, neg_div, neg_neg]
      rw [normSq_eq_norm_sq]
    refine ⟨c, ?_, ?_, ?_, ?_, ?_⟩
    · exact (contDiff_const.sub ((PeriodDomainGeometryDist_vert_contDiff _ _ _).inv
        (PeriodDomainGeometryDist_vert_ne_zero _ _ _))).contDiffOn
    · simp only [c]; rw [hv0, hback]
    · simp only [c]; rw [hv1, hback]
    · intro t _
      rw [him, PeriodDomainGeometryDist_vert_im]
      exact div_pos (Real.exp_pos _)
        (pow_pos (norm_pos_iff.mpr (PeriodDomainGeometryDist_vert_ne_zero _ _ _ t)) 2)
    · rw [hint c _ |ℓ₁ - ℓ₀| (PeriodDomainGeometryDist_invVert_hasDerivAt q _ _ _) ?_]
      · rw [← PeriodDomainGeometryDist_dist_inv q z₁ z₂, UpperHalfPlane.dist_of_re_eq hw, Real.dist_eq,
          abs_sub_comm]
      intro t
      have hn : 0 < ‖PeriodDomainGeometryDist_vert w₁.re ℓ₀ ℓ₁ t‖ := norm_pos_iff.mpr (PeriodDomainGeometryDist_vert_ne_zero _ _ _ t)
      rw [him, PeriodDomainGeometryDist_vert_im, norm_div, norm_pow, norm_mul, Complex.norm_real,
        Complex.norm_I, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have := Real.exp_pos ((1 - t) * ℓ₀ + t * ℓ₁)
      field_simp
      rfl

end HodgeLean.Foundations.Program
