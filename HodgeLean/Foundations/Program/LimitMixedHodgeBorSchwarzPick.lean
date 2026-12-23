module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Analysis.SpecialFunctions.Artanh

@[expose] public section

/-!
# The Schwarz--Pick lemma for the hyperbolic metric on `ℍ`

Track E1, stage BOR. A holomorphic map `f : ℍ → ℍ` does not increase Mathlib's
hyperbolic distance on the upper half plane (`UpperHalfPlane.dist`). The proof conjugates `f` by
the Cayley transforms `z ↦ (z - a) / (z - ā)` and `w ↦ (w - f a) / (w - conj (f a))`, which send
`a` and `f a` to the centre of the unit disc, and applies Mathlib's Schwarz lemma
(`Complex.norm_le_norm_of_mapsTo_ball`); `UpperHalfPlane.tanh_half_dist` identifies the moduli of
the transforms with `tanh (d / 2)`.

Consequences used by the Borel argument: the imaginary part of a holomorphic self-map changes by
a factor at most `exp d` (`e1bor_im_le_exp_dist_mul_im`), and the hyperbolic displacement of
the translation `z ↦ z + t` satisfies `exp d(z, z + t) ≤ (1 + |t| / Im z)²`
(`e1bor_exp_dist_vadd_le`).
-/

noncomputable section

open Complex Set Metric Filter
open scoped UpperHalfPlane ComplexConjugate Manifold

namespace HodgeLean.Foundations.Program

/-- The Cayley transform of `ℍ` centred at `a`: `z ↦ (z - a) / (z - ā)`, which maps `ℍ` into the
unit disc and `a` to `0`.
Source: Ahlfors, *Complex Analysis*, 3rd ed., ch. 4, §5.1 (the Schwarz--Pick lemma); Rudin,
*Real and Complex Analysis*, Theorem 12.4. -/
def e1bor_cayley (a : ℍ) (z : ℂ) : ℂ :=
  (z - a) / (z - conj (a : ℂ))

example (a : ℍ) : e1bor_cayley a a = 0 := by simp [e1bor_cayley]

/-- The inverse Cayley transform centred at `a`: `ζ ↦ (a - ā ζ) / (1 - ζ)`, which maps the unit
disc into `ℍ` and `0` to `a`.
Source: Ahlfors, *Complex Analysis*, 3rd ed., ch. 4, §5.1. -/
def e1bor_cayleyInv (a : ℍ) (ζ : ℂ) : ℂ :=
  ((a : ℂ) - conj (a : ℂ) * ζ) / (1 - ζ)

example (a : ℍ) : e1bor_cayleyInv a 0 = a := by simp [e1bor_cayleyInv]

theorem e1bor_conj_ne (a : ℍ) (z : ℂ) (hz : 0 < z.im) : z - conj (a : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp only [sub_im, conj_im, UpperHalfPlane.coe_im, zero_im] at this
  linarith [a.im_pos]

theorem e1bor_norm_cayley_lt_one (a : ℍ) (z : ℂ) (hz : 0 < z.im) : ‖e1bor_cayley a z‖ < 1 := by
  have hne := e1bor_conj_ne a z hz
  rw [e1bor_cayley, norm_div, div_lt_one (norm_pos_iff.mpr hne)]
  have h1 : ‖z - a‖ ^ 2 < ‖z - conj (a : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [sub_re, sub_im, conj_re, conj_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
    nlinarith [a.im_pos]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h1

theorem e1bor_im_cayleyInv (a : ℍ) (ζ : ℂ) (hζ : ‖ζ‖ < 1) :
    0 < (e1bor_cayleyInv a ζ).im := by
  have h1 : (1 : ℂ) - ζ ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [← h] at hζ
    simp at hζ
  have hden : 0 < Complex.normSq (1 - ζ) := Complex.normSq_pos.mpr h1
  have hn : ζ.re * ζ.re + ζ.im * ζ.im < 1 := by
    have : ‖ζ‖ ^ 2 < 1 := by nlinarith [norm_nonneg ζ]
    rwa [Complex.sq_norm, Complex.normSq_apply] at this
  rw [e1bor_cayleyInv, Complex.div_im]
  simp only [sub_im, sub_re, mul_im, mul_re, conj_re, conj_im, one_re, one_im,
    UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  rw [← sub_div, div_pos_iff]
  left
  refine ⟨?_, hden⟩
  nlinarith [a.im_pos]

theorem e1bor_cayley_cayleyInv (a : ℍ) (ζ : ℂ) (hζ : ‖ζ‖ < 1) :
    e1bor_cayley a (e1bor_cayleyInv a ζ) = ζ := by
  have h1 : (1 : ℂ) - ζ ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [← h] at hζ
    simp at hζ
  have ha : (a : ℂ) - conj (a : ℂ) ≠ 0 := e1bor_conj_ne a a a.im_pos
  rw [e1bor_cayley, e1bor_cayleyInv]
  field_simp
  linear_combination ζ * mul_inv_cancel₀ ha

theorem e1bor_cayleyInv_cayley (a : ℍ) (z : ℂ) (hz : 0 < z.im) :
    e1bor_cayleyInv a (e1bor_cayley a z) = z := by
  have hne := e1bor_conj_ne a z hz
  have ha : (a : ℂ) - conj (a : ℂ) ≠ 0 := e1bor_conj_ne a a a.im_pos
  have e1 : 1 - (z - a) / (z - conj (a : ℂ)) = ((a : ℂ) - conj (a : ℂ)) / (z - conj (a : ℂ)) := by
    field_simp; ring
  have e2 : (a : ℂ) - conj (a : ℂ) * ((z - a) / (z - conj (a : ℂ))) =
      ((a : ℂ) - conj (a : ℂ)) * z / (z - conj (a : ℂ)) := by
    field_simp; ring
  rw [e1bor_cayley, e1bor_cayleyInv, e1, e2, div_div_div_cancel_right₀ hne,
    mul_div_cancel_left₀ _ ha]

/-- `tanh (d(z, w) / 2)` is the modulus of the Cayley transform centred at `w`.
Source: Beardon, *The Geometry of Discrete Groups*, §7.2. -/
theorem e1bor_tanh_half_dist (z w : ℍ) :
    Real.tanh (dist z w / 2) = ‖e1bor_cayley w z‖ := by
  rw [UpperHalfPlane.tanh_half_dist, e1bor_cayley, norm_div, Complex.dist_eq, Complex.dist_eq]

/-- **Schwarz--Pick lemma on `ℍ`.** A holomorphic map `f : ℍ → ℍ` does not increase the
hyperbolic distance.
Source: Pick, *Über die Beschränkungen analytischer Funktionen*, Math. Ann. 77 (1916);
Ahlfors, *Conformal Invariants*, §1-2; Beardon, *The Geometry of Discrete Groups*, §7.2. -/
theorem e1bor_dist_le_of_mdifferentiable {f : ℍ → ℍ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z ↦ (f z : ℂ))) (z w : ℍ) :
    dist (f z) (f w) ≤ dist z w := by
  rw [UpperHalfPlane.mdifferentiable_iff] at hf
  set g : ℂ → ℂ := fun ζ ↦
    e1bor_cayley (f w) (f (UpperHalfPlane.ofComplex (e1bor_cayleyInv w ζ)) : ℂ) with hg
  have hmaps_inv : MapsTo (e1bor_cayleyInv w) (ball 0 1) {z : ℂ | 0 < z.im} := fun ζ hζ ↦
    e1bor_im_cayleyInv w ζ (mem_ball_zero_iff.mp hζ)
  have hdiff_inv : DifferentiableOn ℂ (e1bor_cayleyInv w) (ball 0 1) := by
    intro ζ hζ
    have h1 : (1 : ℂ) - ζ ≠ 0 := by
      intro h
      rw [sub_eq_zero] at h
      rw [← h, mem_ball_zero_iff] at hζ
      simp at hζ
    unfold e1bor_cayleyInv
    exact ((differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id)
      |>.div ((differentiableAt_const _).sub differentiableAt_id) h1).differentiableWithinAt
  have hd : DifferentiableOn ℂ g (ball 0 1) := by
    intro ζ hζ
    have hc := (hf.comp hdiff_inv hmaps_inv) ζ hζ
    have him : 0 < ((f (UpperHalfPlane.ofComplex (e1bor_cayleyInv w ζ)) : ℂ)).im :=
      (f _).im_pos
    have hne := e1bor_conj_ne (f w) _ him
    unfold e1bor_cayley at hg
    rw [hg]
    exact (hc.sub_const _).div (hc.sub_const _) hne
  have hmaps : MapsTo g (ball 0 1) (closedBall 0 1) := fun ζ _ ↦ by
    rw [mem_closedBall_zero_iff]
    exact (e1bor_norm_cayley_lt_one _ _ (f _).im_pos).le
  have h0 : g 0 = 0 := by
    simp only [hg]
    have : e1bor_cayleyInv w 0 = w := by simp [e1bor_cayleyInv]
    rw [this, UpperHalfPlane.ofComplex_apply]
    simp [e1bor_cayley]
  have hz := e1bor_norm_cayley_lt_one w z z.im_pos
  have hS := Complex.norm_le_norm_of_mapsTo_ball hd hmaps h0 hz
  have hgz : g (e1bor_cayley w z) = e1bor_cayley (f w) (f z) := by
    simp only [hg]
    rw [e1bor_cayleyInv_cayley w z z.im_pos, UpperHalfPlane.ofComplex_apply]
  rw [hgz] at hS
  have hA := e1bor_tanh_half_dist (f z) (f w)
  have hB := e1bor_tanh_half_dist z w
  have hfz := e1bor_norm_cayley_lt_one (f w) (f z) (f z).im_pos
  have key : dist (f z) (f w) / 2 ≤ dist z w / 2 := by
    rw [← Real.artanh_tanh (dist (f z) (f w) / 2), ← Real.artanh_tanh (dist z w / 2), hA, hB]
    exact Real.artanh_le_artanh (by linarith [norm_nonneg (e1bor_cayley (f w) (f z))]) hz hS
  linarith

/-- The imaginary part of a holomorphic self-map of `ℍ` changes by a factor at most
`exp d(z, w)`.
Source: Beardon, *The Geometry of Discrete Groups*, §7.2; Mathlib `UpperHalfPlane.dist_log_im_le`. -/
theorem e1bor_im_le_exp_dist_mul_im {f : ℍ → ℍ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun z ↦ (f z : ℂ))) (z w : ℍ) :
    (f w).im ≤ Real.exp (dist z w) * (f z).im := by
  have h1 := UpperHalfPlane.dist_log_im_le (f w) (f z)
  have h2 := e1bor_dist_le_of_mdifferentiable hf w z
  have h3 : Real.log (f w).im - Real.log (f z).im ≤ dist z w := by
    rw [UpperHalfPlane.dist_comm w z] at h2
    rw [Real.dist_eq] at h1
    linarith [le_abs_self (Real.log (f w).im - Real.log (f z).im)]
  have h4 : Real.log (f w).im ≤ Real.log (Real.exp (dist z w) * (f z).im) := by
    rw [Real.log_mul (Real.exp_pos _).ne' (f z).im_pos.ne', Real.log_exp]
    linarith
  exact (Real.log_le_log_iff (f w).im_pos (by positivity)).mp h4

/-- The hyperbolic displacement of a real translation: `exp d(z, z + t) ≤ (1 + |t| / Im z)²`.
Source: Beardon, *The Geometry of Discrete Groups*, §7.2 (`sinh (d/2) = |z - w| / 2√(Im z Im w)`). -/
theorem e1bor_exp_dist_vadd_le (z : ℍ) (t : ℝ) :
    Real.exp (dist z (t +ᵥ z)) ≤ (1 + |t| / z.im) ^ 2 := by
  set s := |t| / (2 * z.im) with hs
  have hs0 : 0 ≤ s := by positivity
  have hsinh : Real.sinh (dist z (t +ᵥ z) / 2) = s := by
    rw [UpperHalfPlane.sinh_half_dist, UpperHalfPlane.vadd_im, Complex.dist_eq,
      UpperHalfPlane.coe_vadd, Real.sqrt_mul_self z.im_pos.le,
      show (z : ℂ) - (t + z) = -(t : ℂ) by ring, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  have hcosh : Real.cosh (dist z (t +ᵥ z) / 2) ≤ 1 + s := by
    have hc := Real.cosh_sq (dist z (t +ᵥ z) / 2)
    rw [hsinh] at hc
    have hpos := Real.cosh_pos (dist z (t +ᵥ z) / 2)
    nlinarith
  have hexp : Real.exp (dist z (t +ᵥ z) / 2) ≤ 1 + 2 * s := by
    rw [← Real.cosh_add_sinh, hsinh]; linarith
  have : Real.exp (dist z (t +ᵥ z)) = Real.exp (dist z (t +ᵥ z) / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [this]
  have h2s : 1 + 2 * s = 1 + |t| / z.im := by
    rw [hs]; field_simp
  rw [← h2s]
  exact pow_le_pow_left₀ (Real.exp_pos _).le hexp 2

end HodgeLean.Foundations.Program
