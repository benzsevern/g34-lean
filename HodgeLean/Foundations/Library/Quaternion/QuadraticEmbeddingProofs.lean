module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.Quaternion

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

public section

open scoped Quaternion

namespace HodgeLean.Foundations.Library.Quaternion.QuadraticEmbeddingProofs

theorem quadratic_embeds_iff_pure_norm_represents_aux {a b d : ℚ} (hd : ¬ IsSquare d) :
    Nonempty (QuadraticAlgebra ℚ d 0 →ₐ[ℚ] ℍ[ℚ, a, 0, b]) ↔
      ∃ x y z : ℚ, -a * x ^ 2 + -b * y ^ 2 + a * b * z ^ 2 = -d := by
  constructor
  · rintro ⟨φ⟩
    obtain ⟨⟨r, x, y, z⟩, hu⟩ := QuadraticAlgebra.lift.symm φ
    rw [zero_smul, add_zero, ← Algebra.algebraMap_eq_smul_one, QuaternionAlgebra.mk_mul_mk,
      QuaternionAlgebra.algebraMap_eq, QuaternionAlgebra.mk.injEq] at hu
    obtain ⟨h0, h1, h2, h3⟩ := hu
    have hr : r = 0 := by
      by_contra hr
      have h2r : 2 * r ≠ 0 := mul_ne_zero two_ne_zero hr
      have hx : x = 0 :=
        (mul_eq_zero.1 (show 2 * r * x = 0 by linear_combination h1)).resolve_left h2r
      have hy : y = 0 :=
        (mul_eq_zero.1 (show 2 * r * y = 0 by linear_combination h2)).resolve_left h2r
      have hz : z = 0 :=
        (mul_eq_zero.1 (show 2 * r * z = 0 by linear_combination h3)).resolve_left h2r
      rw [hx, hy, hz] at h0
      exact hd ⟨r, by linear_combination -h0⟩
    rw [hr] at h0
    exact ⟨x, y, z, by linear_combination -h0⟩
  · rintro ⟨x, y, z, h⟩
    refine ⟨QuadraticAlgebra.lift ⟨⟨0, x, y, z⟩, ?_⟩⟩
    rw [zero_smul, add_zero, ← Algebra.algebraMap_eq_smul_one, QuaternionAlgebra.mk_mul_mk,
      QuaternionAlgebra.algebraMap_eq, QuaternionAlgebra.mk.injEq]
    exact ⟨by linear_combination -h, by ring, by ring, by ring⟩

end HodgeLean.Foundations.Library.Quaternion.QuadraticEmbeddingProofs
