module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.RingTheory.Int.Basic

@[expose] public section

/-! # Roots of unity of the form `x + y ω` with rational `x`, `y`

For `ω = (-1 + i √3) / 2`, a complex root of unity `t = x + y ω` with `x y : ℚ` is a power of
`-ω`. The proof is elementary: `s = t + t̄ = 2x - y` is a rational algebraic integer, so an integer
of absolute value at most 2; `t` is a root of `X² - s X + 1`, which for `s = ±1, ±2` has its roots
among the powers of `-ω`, and for `s = 0` gives `3 x² = 1`, impossible since `√3` is irrational.
Mathlib only.
-/

noncomputable section

namespace HodgeLean.Foundations.NumberTheory.EisensteinRootOfUnity

open Complex

/-- A complex root of unity `t = x + y ω` with `x y : ℚ` and `ω = (-1 + i √3) / 2` is a power of
`-ω`. Source: Ireland–Rosen, A Classical Introduction to Modern Number Theory (GTM 84), §9.1 (the
units of `ℤ[ω]` are the sixth roots of unity), citation not checked against the text; the proof here
is the elementary one through `t + t̄ ∈ ℤ`. -/
theorem eq_neg_omega_pow_of_pow_eq_one (t : ℂ) (x y : ℚ)
    (ht : t = (x : ℂ) + (y : ℂ) * ((-1 + Complex.I * Real.sqrt 3) / 2)) (m : ℕ) (hm : 0 < m)
    (h1 : t ^ m = 1) :
    ∃ n : ℕ, t = (-((-1 + Complex.I * Real.sqrt 3) / 2)) ^ n := by
  set w : ℂ := (-1 + Complex.I * Real.sqrt 3) / 2 with hw_def
  set wb : ℂ := (-1 - Complex.I * Real.sqrt 3) / 2 with hwb_def
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hsum : w + wb = -1 := by rw [hw_def, hwb_def]; ring
  have hprod : w * wb = 1 := by
    rw [hw_def, hwb_def]
    linear_combination (-((Real.sqrt 3 : ℝ) : ℂ) ^ 2 / 4) * hI + (1 / 4 : ℂ) * h3
  have hq : w ^ 2 + w + 1 = 0 := by
    rw [hw_def]
    linear_combination (((Real.sqrt 3 : ℝ) : ℂ) ^ 2 / 4) * hI - (1 / 4 : ℂ) * h3
  have hwb : wb = -1 - w := by linear_combination hsum
  -- the conjugate of `t`
  set tb : ℂ := (x : ℂ) + (y : ℂ) * wb with htb_def
  have hconj : (starRingEnd ℂ) t = tb := by
    rw [ht, htb_def, hwb_def, hw_def]
    simp only [map_add, map_mul, map_div₀, map_sub, map_neg, map_one, map_ratCast,
      Complex.conj_I, Complex.conj_ofReal, map_ofNat]
    ring
  have hnorm : ‖t‖ = 1 := Complex.norm_eq_one_of_pow_eq_one h1 hm.ne'
  have htt : t * tb = 1 := by
    rw [← hconj, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  have ht0 : t ≠ 0 := by
    intro h
    rw [h, zero_mul] at htt
    exact zero_ne_one htt
  -- `tb` is a power of `t`, so `t + tb` is integral over `ℤ`
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have htbk : tb = t ^ k := by
    apply mul_left_cancel₀ ht0
    rw [htt, ← pow_succ', h1]
  have hti : IsIntegral ℤ t := by
    refine IsIntegral.of_pow (n := k + 1) (by omega) ?_
    rw [h1]
    exact isIntegral_one
  have hsi : IsIntegral ℤ (t + tb) := hti.add (htbk ▸ hti.pow k)
  have hs : t + tb = (((2 * x - y : ℚ)) : ℂ) := by
    rw [ht, htb_def]
    push_cast
    linear_combination (y : ℂ) * hsum
  have hsQ : IsIntegral ℤ (2 * x - y : ℚ) := by
    rw [← isIntegral_algHom_iff ((algebraMap ℚ ℂ).toIntAlgHom) (algebraMap ℚ ℂ).injective]
    have : ((algebraMap ℚ ℂ).toIntAlgHom) (2 * x - y : ℚ) = t + tb := by
      rw [hs]
      exact eq_ratCast _ _
    rw [this]
    exact hsi
  obtain ⟨z, hz⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp hsQ
  have hz' : ((2 * x - y : ℚ)) = (z : ℚ) := by rw [← hz]; simp
  have hsz : t + tb = (z : ℂ) := by rw [hs, hz', Rat.cast_intCast]
  -- `|z| ≤ 2`
  have hzle : |(z : ℝ)| ≤ 2 := by
    have h := norm_add_le t tb
    rw [hsz, hnorm, htbk, norm_pow, hnorm, one_pow] at h
    rw [Complex.norm_intCast] at h
    linarith
  have hz2 : -2 ≤ z ∧ z ≤ 2 := by
    rw [abs_le] at hzle
    constructor
    · exact_mod_cast hzle.1
    · exact_mod_cast hzle.2
  -- the quadratic equation
  have hquad : t ^ 2 - (z : ℂ) * t + 1 = 0 := by
    rw [← hsz, ← htt]
    ring
  have hw3 : w ^ 3 = 1 := by linear_combination (w - 1) * hq
  obtain ⟨hlo, hhi⟩ := hz2
  interval_cases z
  · -- `z = -2`: `t = -1`
    push_cast at hquad
    refine ⟨3, ?_⟩
    have : (t + 1) ^ 2 = 0 := by linear_combination hquad
    have ht1 : t = -1 := by linear_combination (pow_eq_zero_iff (two_ne_zero)).mp this
    rw [ht1]
    linear_combination hw3
  · -- `z = -1`: `t = w` or `t = wb = w ^ 2`
    push_cast at hquad
    have : (t - w) * (t - wb) = 0 := by
      linear_combination hquad + (-t) * hsum + hprod
    rcases mul_eq_zero.mp this with h | h
    · refine ⟨4, ?_⟩
      linear_combination h + (-w) * hw3
    · refine ⟨2, ?_⟩
      linear_combination h + hwb - hq
  · -- `z = 0`: `y = 2 x` and `3 x ^ 2 = 1`, impossible
    exfalso
    have hy : y = 2 * x := by
      have : (2 * x - y : ℚ) = 0 := by exact_mod_cast hz'
      linarith
    have hN : (((x ^ 2 - x * y + y ^ 2 : ℚ)) : ℂ) = 1 := by
      rw [← htt, ht, htb_def]
      push_cast
      linear_combination (-(x : ℂ) * (y : ℂ)) * hsum - (y : ℂ) ^ 2 * hprod
    have hN' : x ^ 2 - x * y + y ^ 2 = 1 := by exact_mod_cast hN
    rw [hy] at hN'
    have h3x : ((3 * x : ℚ) : ℝ) ^ 2 = 3 := by
      push_cast
      have hx3 : x ^ 2 * 3 = 1 := by linear_combination hN'
      have : ((x : ℝ)) ^ 2 * 3 = 1 := by exact_mod_cast hx3
      linear_combination 3 * this
    have hirr : Irrational (Real.sqrt (3 : ℕ)) := Nat.Prime.irrational_sqrt Nat.prime_three
    apply hirr
    refine ⟨|3 * x|, ?_⟩
    push_cast
    rw [← Real.sqrt_sq_eq_abs]
    congr 1
    push_cast at h3x
    exact h3x
  · -- `z = 1`: `t = -w` or `t = -wb = (-w) ^ 5`
    push_cast at hquad
    have : (t + w) * (t + wb) = 0 := by
      linear_combination hquad + t * hsum + hprod
    rcases mul_eq_zero.mp this with h | h
    · refine ⟨1, ?_⟩
      linear_combination h
    · refine ⟨5, ?_⟩
      linear_combination h - hwb + (w ^ 2 * (w - 1) + 1) * hq
  · -- `z = 2`: `t = 1`
    push_cast at hquad
    refine ⟨0, ?_⟩
    have : (t - 1) ^ 2 = 0 := by linear_combination hquad
    linear_combination (pow_eq_zero_iff (two_ne_zero)).mp this

#print axioms eq_neg_omega_pow_of_pow_eq_one

end HodgeLean.Foundations.NumberTheory.EisensteinRootOfUnity
