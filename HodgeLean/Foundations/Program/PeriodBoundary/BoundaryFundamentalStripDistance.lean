module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

@[expose] public section

/-! # Logarithmic distance growth on a covering fundamental strip -/
noncomputable section
open scoped UpperHalfPlane
namespace HodgeLean.Foundations.Program

/-- Hyperbolic distance from a fixed point grows at most logarithmically
with height in the standard real fundamental strip.
Source: Beardon, The Geometry of Discrete Groups, §7.2, the upper-half-plane
metric and vertical geodesics; Schmid, Invent. Math. 22 (1973), §8. -/
theorem boundary_fundamental_strip_distance (z₀ : ℍ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℍ, |z.re| ≤ 1 → 1 ≤ z.im →
      dist z₀ z ≤ C + Real.log z.im := by
  let C := (|z₀.re| + 1) / z₀.im + |Real.log z₀.im| + 1
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro z hx hy
  let w : ℍ := ⟨⟨z.re, z₀.im⟩, z₀.im_pos⟩
  have hwim : w.im = z₀.im := rfl
  have hwre : w.re = z.re := rfl
  have hcoe : dist (z₀ : ℂ) (w : ℂ) ≤ |z₀.re| + 1 := by
    rw [dist_eq_norm]
    calc
      _ ≤ |((z₀ : ℂ) - (w : ℂ)).re| + |((z₀ : ℂ) - (w : ℂ)).im| :=
        Complex.norm_le_abs_re_add_abs_im _
      _ = |z₀.re - z.re| := by
        simp only [Complex.sub_re, Complex.sub_im, UpperHalfPlane.coe_re,
          UpperHalfPlane.coe_im, hwim, hwre, sub_self, abs_zero, add_zero]
      _ ≤ |z₀.re| + |z.re| := by
        simpa only [Real.norm_eq_abs] using norm_sub_le z₀.re z.re
      _ ≤ |z₀.re| + 1 := add_le_add le_rfl hx
  have hsqrt : Real.sqrt (z₀.im * w.im) = z₀.im := by
    rw [hwim, ← pow_two, Real.sqrt_sq z₀.im_pos.le]
  have hhor : dist z₀ w ≤ (|z₀.re| + 1) / z₀.im := by
    have h := UpperHalfPlane.dist_le_dist_coe_div_sqrt z₀ w
    rw [hsqrt] at h
    exact h.trans (div_le_div_of_nonneg_right hcoe z₀.im_pos.le)
  have hvert : dist w z ≤ |Real.log z₀.im| + Real.log z.im := by
    rw [UpperHalfPlane.dist_of_re_eq hwre, Real.dist_eq, hwim]
    have h := norm_sub_le (Real.log z₀.im) (Real.log z.im)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hy)] using h
  have htri := dist_triangle z₀ w z
  dsimp [C]
  linarith

#print axioms boundary_fundamental_strip_distance

/-- The logarithmic distance bound is uniform above any fixed positive
height floor, so finite nonboundary coordinates need not have height one.
Source: Beardon, The Geometry of Discrete Groups, §7.2; Schmid,
Invent. Math. 22 (1973), §8, estimates near partial boundary strata. -/
theorem boundary_fundamental_strip_distance_above
    (z₀ : ℍ) (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℍ, |z.re| ≤ 1 → a ≤ z.im →
      dist z₀ z ≤ C + Real.log (1 + z.im) := by
  obtain ⟨C, hC, hb⟩ := boundary_fundamental_strip_distance z₀
  refine ⟨C + |Real.log a|, by positivity, ?_⟩
  intro z hx hy
  have hlog : 0 ≤ Real.log (1 + z.im) := Real.log_nonneg (by linarith [z.im_pos])
  by_cases hz : 1 ≤ z.im
  · have h := hb z hx hz
    have hl : Real.log z.im ≤ Real.log (1 + z.im) :=
      Real.log_le_log z.im_pos (by linarith)
    linarith [abs_nonneg (Real.log a)]
  · let w : ℍ := ⟨⟨z.re, 1⟩, by norm_num⟩
    have hwre : w.re = z.re := rfl
    have hwim : w.im = 1 := rfl
    have hhor : dist z₀ w ≤ C := by
      simpa only [hwim, Real.log_one, add_zero] using hb w (by simpa only [hwre] using hx) (by rw [hwim])
    have hvert : dist w z ≤ |Real.log a| := by
      rw [UpperHalfPlane.dist_of_re_eq hwre, Real.dist_eq, hwim, Real.log_one,
        zero_sub, abs_neg, abs_of_nonpos (Real.log_nonpos z.im_pos.le (le_of_not_ge hz))]
      have hla : Real.log a ≤ Real.log z.im := Real.log_le_log ha hy
      linarith [neg_le_abs (Real.log a)]
    have htri := dist_triangle z₀ w z
    linarith

#print axioms boundary_fundamental_strip_distance_above
end HodgeLean.Foundations.Program
