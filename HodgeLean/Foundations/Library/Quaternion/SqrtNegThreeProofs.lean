module

public import Mathlib.Algebra.QuaternionBasis
public import Mathlib.Algebra.Order.Field.Rat

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

public section

open scoped Quaternion

namespace HodgeLean.Foundations.Library.Quaternion.SqrtNegThreeProofs

/-- A rational quaternion with square −3 is pure, and its scalar square form takes the value −3. -/
private theorem pure_coordinates_of_sq_neg_three {a b r p s t : ℚ}
    (hx : (⟨r, p, s, t⟩ : ℍ[ℚ, a, 0, b]) * ⟨r, p, s, t⟩ =
      algebraMap ℚ ℍ[ℚ, a, 0, b] (-3)) :
    r = 0 ∧ a * p ^ 2 + b * s ^ 2 - a * b * t ^ 2 = -3 := by
  rw [QuaternionAlgebra.mk_mul_mk, QuaternionAlgebra.algebraMap_eq,
    QuaternionAlgebra.mk.injEq] at hx
  obtain ⟨hre, hi, hj, hk⟩ := hx
  have hr : r = 0 := by
    by_contra hr
    have hp : p = 0 := mul_left_cancel₀ hr (by linear_combination hi / 2)
    have hs : s = 0 := mul_left_cancel₀ hr (by linear_combination hj / 2)
    have ht : t = 0 := mul_left_cancel₀ hr (by linear_combination hk / 2)
    subst hp hs ht
    nlinarith [sq_nonneg r]
  refine ⟨hr, ?_⟩
  subst hr
  linear_combination hre

/-- The plane orthogonal to a pure vector of square −3 contains a vector with nonzero square.
The vector is a scaled projection of one of the three standard pure generators. -/
private theorem exists_orthogonal_vector {a b p s t : ℚ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hq : a * p ^ 2 + b * s ^ 2 - a * b * t ^ 2 = -3) :
    ∃ u v w : ℚ, a * p * u + b * s * v - a * b * t * w = 0 ∧
      a * u ^ 2 + b * v ^ 2 - a * b * w ^ 2 ≠ 0 := by
  by_cases h1 : 3 + a * p ^ 2 = 0
  · by_cases h2 : 3 + b * s ^ 2 = 0
    · have h3 : 3 - a * b * t ^ 2 ≠ 0 := by
        intro h3
        linarith
      refine ⟨-(a * b * t) * p, -(a * b * t) * s, 3 - a * b * t ^ 2, ?_, ?_⟩
      · linear_combination -(a * b * t) * hq
      · have h : a * (-(a * b * t) * p) ^ 2 + b * (-(a * b * t) * s) ^ 2 -
            a * b * (3 - a * b * t ^ 2) ^ 2 = -(3 * (a * b)) * (3 - a * b * t ^ 2) := by
          linear_combination (a * b * t) ^ 2 * hq
        rw [h]
        exact mul_ne_zero (neg_ne_zero.2 (mul_ne_zero three_ne_zero (mul_ne_zero ha hb))) h3
    · refine ⟨b * s * p, 3 + b * s ^ 2, b * s * t, ?_, ?_⟩
      · linear_combination b * s * hq
      · have h : a * (b * s * p) ^ 2 + b * (3 + b * s ^ 2) ^ 2 - a * b * (b * s * t) ^ 2 =
            3 * b * (3 + b * s ^ 2) := by
          linear_combination (b * s) ^ 2 * hq
        rw [h]
        exact mul_ne_zero (mul_ne_zero three_ne_zero hb) h2
  · refine ⟨3 + a * p ^ 2, a * p * s, a * p * t, ?_, ?_⟩
    · linear_combination a * p * hq
    · have h : a * (3 + a * p ^ 2) ^ 2 + b * (a * p * s) ^ 2 - a * b * (a * p * t) ^ 2 =
          3 * a * (3 + a * p ^ 2) := by
        linear_combination (a * p) ^ 2 * hq
      rw [h]
      exact mul_ne_zero (mul_ne_zero three_ne_zero ha) h1

/-- For negative parameters a nonzero value of the scalar square form is negative. -/
private theorem scalar_square_neg {a b u v w : ℚ} (ha : a < 0) (hb : b < 0)
    (h : a * u ^ 2 + b * v ^ 2 - a * b * w ^ 2 ≠ 0) :
    a * u ^ 2 + b * v ^ 2 - a * b * w ^ 2 < 0 := by
  refine lt_of_le_of_ne ?_ h
  have h1 := mul_nonpos_of_nonpos_of_nonneg ha.le (sq_nonneg u)
  have h2 := mul_nonpos_of_nonpos_of_nonneg hb.le (sq_nonneg v)
  have h3 := mul_nonneg (mul_pos_of_neg_of_neg ha hb).le (sq_nonneg w)
  linarith

/-- An algebra map out of `ℍ[ℚ, -3, 0, c]` has no kernel on the span of `1` and `i`. -/
private theorem coordinates_eq_zero_of_map_eq_zero {c : ℚ} {D : Type*} [Ring D] [Algebra ℚ D]
    [Nontrivial D] (f : ℍ[ℚ, -3, 0, c] →ₐ[ℚ] D) {r p : ℚ}
    (h : f ⟨r, p, 0, 0⟩ = 0) : r = 0 ∧ p = 0 := by
  have hn : algebraMap ℚ ℍ[ℚ, -3, 0, c] (r ^ 2 + 3 * p ^ 2) =
      ⟨r, -p, 0, 0⟩ * ⟨r, p, 0, 0⟩ := by
    rw [QuaternionAlgebra.mk_mul_mk, QuaternionAlgebra.algebraMap_eq,
      QuaternionAlgebra.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  have h0 : algebraMap ℚ D (r ^ 2 + 3 * p ^ 2) = 0 := by
    rw [← f.commutes, hn, map_mul, h, mul_zero]
  have hs : r ^ 2 + 3 * p ^ 2 = 0 := (map_eq_zero (algebraMap ℚ D)).1 h0
  constructor
  · exact pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg r, sq_nonneg p])
  · exact pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg r, sq_nonneg p])

/-- An algebra map out of `ℍ[ℚ, -3, 0, c]` with `c ≠ 0` is injective. -/
private theorem algHom_injective {c : ℚ} (hc : c ≠ 0) {D : Type*} [Ring D] [Algebra ℚ D]
    [Nontrivial D] (f : ℍ[ℚ, -3, 0, c] →ₐ[ℚ] D) : Function.Injective f := by
  refine (injective_iff_map_eq_zero f).2 fun q hq => ?_
  obtain ⟨r, p, s, t⟩ := q
  have h1 : (⟨r, p, 0, 0⟩ : ℍ[ℚ, -3, 0, c]) =
      (1 / 2 : ℚ) • ⟨r, p, s, t⟩ -
        (1 / 6 : ℚ) • (⟨0, 1, 0, 0⟩ * ⟨r, p, s, t⟩ * ⟨0, 1, 0, 0⟩) := by
    rw [QuaternionAlgebra.mk_mul_mk, QuaternionAlgebra.mk_mul_mk, QuaternionAlgebra.smul_mk,
      QuaternionAlgebra.smul_mk, QuaternionAlgebra.mk_sub_mk, QuaternionAlgebra.mk.injEq]
    simp only [smul_eq_mul]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  have hrp : r = 0 ∧ p = 0 := coordinates_eq_zero_of_map_eq_zero f (by
    rw [h1, map_sub, map_smul, map_smul, map_mul, map_mul, hq, mul_zero, zero_mul, smul_zero,
      smul_zero, sub_zero])
  obtain ⟨rfl, rfl⟩ := hrp
  have h2 : (⟨c * s, c * t, 0, 0⟩ : ℍ[ℚ, -3, 0, c]) = ⟨0, 0, s, t⟩ * ⟨0, 0, 1, 0⟩ := by
    rw [QuaternionAlgebra.mk_mul_mk, QuaternionAlgebra.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  obtain ⟨hs, ht⟩ := coordinates_eq_zero_of_map_eq_zero f (by rw [h2, map_mul, hq, zero_mul])
  rw [(mul_eq_zero.1 hs).resolve_left hc, (mul_eq_zero.1 ht).resolve_left hc]
  rfl

/-- Two anticommuting quaternions with squares −3 and `c ≠ 0` give a presentation whose first
generator is the first of the two. -/
private theorem exists_presentation_of_generators {a b c : ℚ} (hc : c ≠ 0)
    (x y : ℍ[ℚ, a, 0, b]) (hx : x * x = algebraMap ℚ ℍ[ℚ, a, 0, b] (-3))
    (hy : y * y = algebraMap ℚ ℍ[ℚ, a, 0, b] c) (hyx : y * x = -(x * y)) :
    ∃ e : ℍ[ℚ, -3, 0, c] ≃ₐ[ℚ] ℍ[ℚ, a, 0, b], e ⟨0, 1, 0, 0⟩ = x := by
  let B : QuaternionAlgebra.Basis ℍ[ℚ, a, 0, b] (-3 : ℚ) 0 c :=
    { i := x
      j := y
      k := x * y
      i_mul_i := by rw [hx, Algebra.algebraMap_eq_smul_one, zero_smul, add_zero]
      j_mul_j := by rw [hy, Algebra.algebraMap_eq_smul_one]
      i_mul_j := rfl
      j_mul_i := by rw [hyx, zero_smul, zero_sub] }
  have hinj : Function.Injective B.liftHom := algHom_injective hc B.liftHom
  have hdim : Module.finrank ℚ ℍ[ℚ, -3, 0, c] = Module.finrank ℚ ℍ[ℚ, a, 0, b] := by
    rw [QuaternionAlgebra.finrank_eq_four, QuaternionAlgebra.finrank_eq_four]
  have hsurj : Function.Surjective B.liftHom :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := B.liftHom.toLinearMap) hdim).1 hinj
  refine ⟨AlgEquiv.ofBijective B.liftHom ⟨hinj, hsurj⟩, ?_⟩
  change algebraMap ℚ ℍ[ℚ, a, 0, b] 0 + (1 : ℚ) • x + (0 : ℚ) • y + (0 : ℚ) • (x * y) = x
  rw [map_zero, one_smul, zero_smul, zero_smul, zero_add, add_zero, add_zero]

theorem quaternion_presentation_of_sqrt_neg_three_aux {a b : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (x : ℍ[ℚ, a, 0, b])
    (hx : x * x = algebraMap ℚ ℍ[ℚ, a, 0, b] (-3)) :
    ∃ c : ℚ, c ≠ 0 ∧ (a < 0 → b < 0 → c < 0) ∧
      ∃ e : ℍ[ℚ, -3, 0, c] ≃ₐ[ℚ] ℍ[ℚ, a, 0, b],
        e ⟨0, 1, 0, 0⟩ = x := by
  obtain ⟨r, p, s, t⟩ := x
  obtain ⟨rfl, hq⟩ := pure_coordinates_of_sq_neg_three hx
  obtain ⟨u, v, w, horth, hne⟩ := exists_orthogonal_vector ha hb hq
  refine ⟨a * u ^ 2 + b * v ^ 2 - a * b * w ^ 2, hne,
    fun ha' hb' => scalar_square_neg ha' hb' hne,
    exists_presentation_of_generators hne ⟨0, p, s, t⟩ ⟨0, u, v, w⟩ hx ?_ ?_⟩
  · rw [QuaternionAlgebra.mk_mul_mk, QuaternionAlgebra.algebraMap_eq,
      QuaternionAlgebra.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  · rw [QuaternionAlgebra.mk_mul_mk, QuaternionAlgebra.mk_mul_mk, QuaternionAlgebra.neg_mk,
      QuaternionAlgebra.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination 2 * horth
    all_goals ring

end HodgeLean.Foundations.Library.Quaternion.SqrtNegThreeProofs
