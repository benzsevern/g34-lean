module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

@[expose] public section

/-! # Relative Euclidean disks in hyperbolic balls -/
noncomputable section
open scoped UpperHalfPlane
namespace HodgeLean.Foundations.Program

/-- A Euclidean disk whose radius is a fixed small multiple of the height
lies in a prescribed hyperbolic ball, uniformly in its centre.
Source: Schmid, Invent. Math. 22 (1973), §8, (8.14)--(8.16);
the upper-half-plane distance formula. -/
theorem boundary_relative_hyperbolic_ball (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ ∀ z w : ℍ,
      dist (z : ℂ) (w : ℂ) < c * z.im → dist z w < ε := by
  let c := min (1 / 2 : ℝ) (Real.sinh (ε / 2))
  have hc : 0 < c := lt_min (by norm_num) (Real.sinh_pos_iff.2 (by linarith))
  refine ⟨c, hc, min_le_left _ _, ?_⟩
  intro z w hd
  have hc₁ : c ≤ 1 / 2 := min_le_left _ _
  have hc₂ : c ≤ Real.sinh (ε / 2) := min_le_right _ _
  have hd' : dist (z : ℂ) (w : ℂ) < z.im / 2 := by
    have := hd.trans_le (mul_le_mul_of_nonneg_right hc₁ z.im_pos.le)
    linarith
  have him : |z.im - w.im| ≤ dist (z : ℂ) (w : ℂ) := by
    simpa only [dist_eq_norm, Complex.sub_im, UpperHalfPlane.coe_im] using
      Complex.abs_im_le_norm ((z : ℂ) - (w : ℂ))
  have hw : z.im / 2 < w.im := by
    have := le_abs_self (z.im - w.im)
    linarith
  have hs : z.im / 2 ≤ Real.sqrt (z.im * w.im) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [z.im_pos]
  have hden : z.im ≤ 2 * Real.sqrt (z.im * w.im) := by linarith
  have hratio : dist (z : ℂ) (w : ℂ) / (2 * Real.sqrt (z.im * w.im)) <
      Real.sinh (ε / 2) := by
    calc
      _ ≤ dist (z : ℂ) (w : ℂ) / z.im :=
        div_le_div_of_nonneg_left (dist_nonneg) z.im_pos hden
      _ < c := (div_lt_iff₀ z.im_pos).2 hd
      _ ≤ _ := hc₂
  have ha := Real.arsinh_lt_arsinh.2 hratio
  rw [Real.arsinh_sinh] at ha
  rw [UpperHalfPlane.dist_eq]
  linarith

#print axioms boundary_relative_hyperbolic_ball
end HodgeLean.Foundations.Program
