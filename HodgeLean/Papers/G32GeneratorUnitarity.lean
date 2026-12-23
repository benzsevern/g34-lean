module

public import HodgeLean.Foundations.Program.G32GroupDefs
public import HodgeLean.Papers.PapersArithmetic

@[expose] public section

/-! # Unitarity of the printed G32 generators -/

namespace HodgeLean.Papers

open Polynomial Matrix

/-- Powers of `ω` modulo `ω² + ω + 1`. -/
theorem papers3b_omega_pow {K : Type*} [Field K] (ω : K) (hω : ω ^ 2 + ω + 1 = 0) :
    ω ^ 2 = -ω - 1 ∧ ω ^ 3 = 1 ∧ ω ^ 4 = ω ∧ ω ^ 5 = -ω - 1 ∧ ω ^ 6 = 1 := by
  refine ⟨by linear_combination hω, by linear_combination (ω - 1) * hω,
    by linear_combination (ω ^ 2 - ω) * hω, by linear_combination (ω ^ 3 - ω ^ 2 + 1) * hω,
    by linear_combination (ω ^ 4 - ω ^ 3 + ω - 1) * hω⟩

/-- Reduce a polynomial identity in `ω` modulo `ω² + ω + 1`. -/
macro "papers3b_omega_ring " h:term : tactic =>
  `(tactic| (ring_nf; all_goals (try simp only [($h).1, ($h).2.1, ($h).2.2.1, ($h).2.2.2.1, ($h).2.2.2.2]); all_goals ring_nf))

theorem papers_g32_r1_unitary_aux (ω : ℂ) (hω : ω ^ 2 + ω + 1 = 0) :
    g32R1 ω ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  have hc := conj_omega ω hω
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [g32R1, Fin.zero_eta, Fin.isValue, Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val_zero, star_apply, RCLike.star_def, Fin.sum_univ_four, map_div₀, map_add, hc, map_ofNat, cons_val_one, map_mul, map_one, cons_val, map_zero, mul_zero, add_zero, map_neg, mul_neg, neg_mul, neg_neg, one_apply_eq]
    papers3b_omega_ring papers3b_omega_pow ω hω
  · simp only [g32R1, Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val_zero, star_apply, cons_val_one, RCLike.star_def, Fin.sum_univ_four, map_neg, map_div₀, map_add, hc, map_ofNat, mul_neg, cons_val, map_zero, mul_zero, add_zero, map_sub, map_one, neg_mul, ne_eq, zero_ne_one, not_false_eq_true, one_apply_ne]
    papers3b_omega_ring papers3b_omega_pow ω hω
  · simp only [g32R1, Fin.zero_eta, Fin.isValue, Fin.reduceFinMk, Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val_zero, star_apply, cons_val, cons_val_one, RCLike.star_def, Fin.sum_univ_four, map_zero, mul_zero, add_zero, map_one, mul_one, ne_eq, Fin.reduceEq, not_false_eq_true, one_apply_ne]
  · simp only [g32R1, Fin.zero_eta, Fin.isValue, Fin.reduceFinMk, Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val_zero, star_apply, cons_val, cons_val_one, RCLike.star_def, Fin.sum_univ_four, map_div₀, map_add, hc, map_ofNat, map_sub, map_one, map_zero, mul_zero, add_zero, neg_mul, ne_eq, Fin.reduceEq, not_false_eq_true, one_apply_ne]
    papers3b_omega_ring papers3b_omega_pow ω hω
  · simp only [g32R1, Fin.mk_one, Fin.isValue, Fin.zero_eta, Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val_one, cons_val_zero, star_apply, RCLike.star_def, Fin.sum_univ_four, map_div₀, map_add, hc, map_ofNat, neg_mul, map_mul, map_one, cons_val, map_zero, mul_zero, add_zero, map_neg, mul_neg, ne_eq, one_ne_zero, not_false_eq_true, one_apply_ne]
    papers3b_omega_ring papers3b_omega_pow ω hω
  · simp only [g32R1, Fin.mk_one, Fin.isValue, Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val_one, cons_val_zero, star_apply, RCLike.star_def, Fin.sum_univ_four, map_neg, map_div₀, map_add, hc, map_ofNat, mul_neg, neg_mul, neg_neg, cons_val, map_zero, mul_zero, add_zero, map_sub, map_one, one_apply_eq]
    papers3b_omega_ring papers3b_omega_pow ω hω
  · simp only [g32R1, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val_one, cons_val_zero, star_apply, cons_val, RCLike.star_def, Fin.sum_univ_four, map_zero, mul_zero, add_zero, map_one, mul_one, ne_eq, Fin.reduceEq, not_false_eq_true, one_apply_ne]
  · simp only [g32R1, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val_one, cons_val_zero, star_apply, cons_val, RCLike.star_def, Fin.sum_univ_four, map_div₀, map_add, hc, map_ofNat, neg_mul, map_sub, map_one, map_zero, mul_zero, add_zero, ne_eq, Fin.reduceEq, not_false_eq_true, one_apply_ne]
    papers3b_omega_ring papers3b_omega_pow ω hω
  · simp only [g32R1, Fin.reduceFinMk, Fin.zero_eta, Fin.isValue, Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val, cons_val_one, cons_val_zero, star_apply, RCLike.star_def, Fin.sum_univ_four, map_div₀, map_add, hc, map_ofNat, zero_mul, map_mul, map_one, add_zero, map_zero, mul_zero, map_neg, mul_neg, neg_zero, ne_eq, Fin.reduceEq, not_false_eq_true, one_apply_ne]
  · simp only [g32R1, Fin.reduceFinMk, Fin.mk_one, Fin.isValue, Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val, cons_val_one, cons_val_zero, star_apply, RCLike.star_def, Fin.sum_univ_four, map_neg, map_div₀, map_add, hc, map_ofNat, mul_neg, zero_mul, neg_zero, add_zero, map_zero, mul_zero, map_sub, map_one, ne_eq, Fin.reduceEq, not_false_eq_true, one_apply_ne]
  · simp only [g32R1, Fin.reduceFinMk, Matrix.mul_apply, Fin.isValue, of_apply, cons_val', cons_val_fin_one, cons_val, cons_val_one, cons_val_zero, star_apply, RCLike.star_def, Fin.sum_univ_four, map_zero, mul_zero, add_zero, map_one, mul_one, zero_add, one_apply_eq]
  · simp only [g32R1, Fin.reduceFinMk, Matrix.mul_apply, Fin.isValue, of_apply, cons_val', cons_val_fin_one, cons_val, cons_val_one, cons_val_zero, star_apply, RCLike.star_def, Fin.sum_univ_four, map_div₀, map_add, hc, map_ofNat, zero_mul, map_sub, map_one, add_zero, map_zero, mul_zero, ne_eq, Fin.reduceEq, not_false_eq_true, one_apply_ne]
  · simp only [g32R1, Fin.reduceFinMk, Fin.zero_eta, Fin.isValue, Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val, cons_val_one, star_apply, cons_val_zero, RCLike.star_def, Fin.sum_univ_four, map_div₀, map_add, hc, map_ofNat, map_mul, map_one, map_zero, mul_zero, add_zero, map_neg, mul_neg, ne_eq, Fin.reduceEq, not_false_eq_true, one_apply_ne]
    papers3b_omega_ring papers3b_omega_pow ω hω
  · simp only [g32R1, Fin.reduceFinMk, Fin.mk_one, Fin.isValue, Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val, cons_val_one, star_apply, cons_val_zero, RCLike.star_def, Fin.sum_univ_four, map_neg, map_div₀, map_add, hc, map_ofNat, mul_neg, map_zero, mul_zero, add_zero, map_sub, map_one, ne_eq, Fin.reduceEq, not_false_eq_true, one_apply_ne]
    papers3b_omega_ring papers3b_omega_pow ω hω
  · simp only [g32R1, Fin.reduceFinMk, Matrix.mul_apply, Fin.isValue, of_apply, cons_val', cons_val_fin_one, cons_val, cons_val_one, star_apply, cons_val_zero, RCLike.star_def, Fin.sum_univ_four, map_zero, mul_zero, add_zero, map_one, mul_one, ne_eq, Fin.reduceEq, not_false_eq_true, one_apply_ne]
  · simp only [g32R1, Fin.reduceFinMk, Matrix.mul_apply, Fin.isValue, of_apply, cons_val', cons_val_fin_one, cons_val, cons_val_one, star_apply, RCLike.star_def, Fin.sum_univ_four, cons_val_zero, map_div₀, map_add, hc, map_ofNat, map_sub, map_one, map_zero, mul_zero, add_zero, one_apply_eq]
    papers3b_omega_ring papers3b_omega_pow ω hω

theorem papers_g32_r2_unitary_aux (ω : ℂ) (hω : ω ^ 2 + ω + 1 = 0) :
    g32R2 ω ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  have hc := conj_omega ω hω
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [g32R2, Fin.zero_eta, Fin.isValue, Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val_zero, star_apply, RCLike.star_def, Fin.sum_univ_four, map_div₀, map_sub, map_one, hc, map_ofNat, cons_val_one, map_add, map_mul, cons_val, map_zero, mul_zero, add_zero, one_apply_eq]
    papers3b_omega_ring papers3b_omega_pow ω hω
  · simp only [g32R2, Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val_zero, star_apply, cons_val_one, RCLike.star_def, Fin.sum_univ_four, map_div₀, map_sub, map_one, hc, map_ofNat, cons_val, map_neg, map_add, mul_neg, map_zero, mul_zero, add_zero, ne_eq, zero_ne_one, not_false_eq_true, one_apply_ne]
    papers3b_omega_ring papers3b_omega_pow ω hω
  · simp only [g32R2, Fin.zero_eta, Fin.isValue, Fin.reduceFinMk, Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val_zero, star_apply, cons_val, cons_val_one, RCLike.star_def, Fin.sum_univ_four, map_div₀, map_sub, map_one, hc, map_ofNat, map_neg, map_add, mul_neg, map_zero, mul_zero, add_zero, ne_eq, Fin.reduceEq, not_false_eq_true, one_apply_ne]
    papers3b_omega_ring papers3b_omega_pow ω hω
  · simp only [g32R2, Fin.zero_eta, Fin.isValue, Fin.reduceFinMk, Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val_zero, star_apply, cons_val, cons_val_one, RCLike.star_def, Fin.sum_univ_four, map_zero, mul_zero, add_zero, map_one, mul_one, ne_eq, Fin.reduceEq, not_false_eq_true, one_apply_ne]
  · simp only [g32R2, Fin.mk_one, Fin.isValue, Fin.zero_eta, Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val_one, cons_val_zero, star_apply, RCLike.star_def, Fin.sum_univ_four, map_div₀, map_sub, map_one, hc, map_ofNat, map_add, map_mul, cons_val, neg_mul, map_zero, mul_zero, add_zero, ne_eq, one_ne_zero, not_false_eq_true, one_apply_ne]
    papers3b_omega_ring papers3b_omega_pow ω hω
  · simp only [g32R2, Fin.mk_one, Fin.isValue, Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val_one, cons_val_zero, star_apply, RCLike.star_def, Fin.sum_univ_four, map_div₀, map_sub, map_one, hc, map_ofNat, cons_val, map_neg, map_add, mul_neg, neg_mul, neg_neg, map_zero, mul_zero, add_zero, one_apply_eq]
    papers3b_omega_ring papers3b_omega_pow ω hω
  · simp only [g32R2, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val_one, cons_val_zero, star_apply, cons_val, RCLike.star_def, Fin.sum_univ_four, map_div₀, map_sub, map_one, hc, map_ofNat, map_neg, map_add, mul_neg, neg_mul, map_zero, mul_zero, add_zero, ne_eq, Fin.reduceEq, not_false_eq_true, one_apply_ne]
    papers3b_omega_ring papers3b_omega_pow ω hω
  · simp only [g32R2, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val_one, cons_val_zero, star_apply, cons_val, RCLike.star_def, Fin.sum_univ_four, map_zero, mul_zero, add_zero, map_one, mul_one, ne_eq, Fin.reduceEq, not_false_eq_true, one_apply_ne]
  · simp only [g32R2, Fin.reduceFinMk, Fin.zero_eta, Fin.isValue, Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val, cons_val_one, cons_val_zero, star_apply, RCLike.star_def, Fin.sum_univ_four, map_div₀, map_sub, map_one, hc, map_ofNat, map_add, map_mul, neg_mul, map_zero, mul_zero, add_zero, ne_eq, Fin.reduceEq, not_false_eq_true, one_apply_ne]
    papers3b_omega_ring papers3b_omega_pow ω hω
  · simp only [g32R2, Fin.reduceFinMk, Fin.mk_one, Fin.isValue, Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val, cons_val_one, cons_val_zero, star_apply, RCLike.star_def, Fin.sum_univ_four, map_div₀, map_sub, map_one, hc, map_ofNat, neg_mul, map_neg, map_add, mul_neg, map_zero, mul_zero, add_zero, ne_eq, Fin.reduceEq, not_false_eq_true, one_apply_ne]
    papers3b_omega_ring papers3b_omega_pow ω hω
  · simp only [g32R2, Fin.reduceFinMk, Matrix.mul_apply, Fin.isValue, of_apply, cons_val', cons_val_fin_one, cons_val, cons_val_one, cons_val_zero, star_apply, RCLike.star_def, Fin.sum_univ_four, map_div₀, map_sub, map_one, hc, map_ofNat, map_neg, map_add, mul_neg, neg_mul, neg_neg, map_zero, mul_zero, add_zero, one_apply_eq]
    papers3b_omega_ring papers3b_omega_pow ω hω
  · simp only [g32R2, Fin.reduceFinMk, Matrix.mul_apply, Fin.isValue, of_apply, cons_val', cons_val_fin_one, cons_val, cons_val_one, cons_val_zero, star_apply, RCLike.star_def, Fin.sum_univ_four, map_zero, mul_zero, add_zero, map_one, mul_one, ne_eq, Fin.reduceEq, not_false_eq_true, one_apply_ne]
  · simp only [g32R2, Fin.reduceFinMk, Fin.zero_eta, Fin.isValue, Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val, cons_val_one, star_apply, cons_val_zero, RCLike.star_def, Fin.sum_univ_four, map_div₀, map_sub, map_one, hc, map_ofNat, zero_mul, map_add, map_mul, add_zero, map_zero, mul_zero, ne_eq, Fin.reduceEq, not_false_eq_true, one_apply_ne]
  · simp only [g32R2, Fin.reduceFinMk, Fin.mk_one, Fin.isValue, Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val, cons_val_one, star_apply, cons_val_zero, RCLike.star_def, Fin.sum_univ_four, map_div₀, map_sub, map_one, hc, map_ofNat, zero_mul, add_zero, map_neg, map_add, mul_neg, neg_zero, map_zero, mul_zero, ne_eq, Fin.reduceEq, not_false_eq_true, one_apply_ne]
  · simp only [g32R2, Fin.reduceFinMk, Matrix.mul_apply, Fin.isValue, of_apply, cons_val', cons_val_fin_one, cons_val, cons_val_one, star_apply, cons_val_zero, RCLike.star_def, Fin.sum_univ_four, map_div₀, map_sub, map_one, hc, map_ofNat, zero_mul, map_neg, map_add, mul_neg, neg_zero, add_zero, map_zero, mul_zero, ne_eq, Fin.reduceEq, not_false_eq_true, one_apply_ne]
  · simp only [g32R2, Fin.reduceFinMk, Matrix.mul_apply, Fin.isValue, of_apply, cons_val', cons_val_fin_one, cons_val, cons_val_one, star_apply, RCLike.star_def, Fin.sum_univ_four, cons_val_zero, map_zero, mul_zero, add_zero, map_one, mul_one, zero_add, one_apply_eq]

theorem papers_g32_x_unitary_aux (ω : ℂ) (hω : ω ^ 2 + ω + 1 = 0) :
    g32X ω ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  have hc := conj_omega ω hω
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [g32X, Fin.zero_eta, Fin.isValue, Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val_zero, star_apply, RCLike.star_def, Fin.sum_univ_four, map_neg, map_one, mul_neg, mul_one, neg_neg, cons_val_one, map_zero, mul_zero, add_zero, cons_val, one_apply_eq]
  · simp only [g32X, Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val_zero, star_apply, cons_val_one, RCLike.star_def, Fin.sum_univ_four, map_zero, mul_zero, map_neg, map_div₀, map_add, hc, map_ofNat, mul_neg, zero_mul, neg_zero, add_zero, cons_val, map_mul, map_one, map_sub, ne_eq, zero_ne_one, not_false_eq_true, one_apply_ne]
  · simp only [g32X, Fin.zero_eta, Fin.isValue, Fin.reduceFinMk, Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val_zero, star_apply, cons_val, cons_val_one, RCLike.star_def, Fin.sum_univ_four, map_zero, mul_zero, map_div₀, map_add, hc, map_ofNat, zero_mul, add_zero, map_neg, mul_neg, neg_zero, ne_eq, Fin.reduceEq, not_false_eq_true, one_apply_ne]
  · simp only [g32X, Fin.zero_eta, Fin.isValue, Fin.reduceFinMk, Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val_zero, star_apply, cons_val, cons_val_one, RCLike.star_def, Fin.sum_univ_four, map_zero, mul_zero, map_neg, map_div₀, map_add, hc, map_ofNat, mul_neg, zero_mul, neg_zero, add_zero, map_sub, map_one, map_mul, ne_eq, Fin.reduceEq, not_false_eq_true, one_apply_ne]
  · simp only [g32X, Fin.mk_one, Fin.isValue, Fin.zero_eta, Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val_one, cons_val_zero, star_apply, RCLike.star_def, Fin.sum_univ_four, map_neg, map_one, mul_neg, mul_one, neg_zero, map_zero, mul_zero, add_zero, cons_val, ne_eq, one_ne_zero, not_false_eq_true, one_apply_ne]
  · simp only [g32X, Fin.mk_one, Fin.isValue, Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val_one, cons_val_zero, star_apply, RCLike.star_def, Fin.sum_univ_four, map_zero, mul_zero, map_neg, map_div₀, map_add, hc, map_ofNat, mul_neg, neg_mul, neg_neg, zero_add, cons_val, map_mul, map_one, map_sub, one_apply_eq]
    papers3b_omega_ring papers3b_omega_pow ω hω
  · simp only [g32X, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val_one, cons_val_zero, star_apply, cons_val, RCLike.star_def, Fin.sum_univ_four, map_zero, mul_zero, map_div₀, map_add, hc, map_ofNat, neg_mul, zero_add, map_neg, mul_neg, neg_neg, ne_eq, Fin.reduceEq, not_false_eq_true, one_apply_ne]
    papers3b_omega_ring papers3b_omega_pow ω hω
  · simp only [g32X, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val_one, cons_val_zero, star_apply, cons_val, RCLike.star_def, Fin.sum_univ_four, map_zero, mul_zero, map_neg, map_div₀, map_add, hc, map_ofNat, mul_neg, neg_mul, neg_neg, zero_add, map_sub, map_one, map_mul, ne_eq, Fin.reduceEq, not_false_eq_true, one_apply_ne]
    papers3b_omega_ring papers3b_omega_pow ω hω
  · simp only [g32X, Fin.reduceFinMk, Fin.zero_eta, Fin.isValue, Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val, cons_val_one, cons_val_zero, star_apply, RCLike.star_def, Fin.sum_univ_four, map_neg, map_one, mul_neg, mul_one, neg_zero, map_zero, mul_zero, add_zero, ne_eq, Fin.reduceEq, not_false_eq_true, one_apply_ne]
  · simp only [g32X, Fin.reduceFinMk, Fin.mk_one, Fin.isValue, Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val, cons_val_one, cons_val_zero, star_apply, RCLike.star_def, Fin.sum_univ_four, map_zero, mul_zero, map_neg, map_div₀, map_add, hc, map_ofNat, mul_neg, zero_add, map_mul, map_one, neg_mul, neg_neg, map_sub, ne_eq, Fin.reduceEq, not_false_eq_true, one_apply_ne]
    papers3b_omega_ring papers3b_omega_pow ω hω
  · simp only [g32X, Fin.reduceFinMk, Matrix.mul_apply, Fin.isValue, of_apply, cons_val', cons_val_fin_one, cons_val, cons_val_one, cons_val_zero, star_apply, RCLike.star_def, Fin.sum_univ_four, map_zero, mul_zero, map_div₀, map_add, hc, map_ofNat, zero_add, map_neg, mul_neg, neg_mul, neg_neg, one_apply_eq]
    papers3b_omega_ring papers3b_omega_pow ω hω
  · simp only [g32X, Fin.reduceFinMk, Matrix.mul_apply, Fin.isValue, of_apply, cons_val', cons_val_fin_one, cons_val, cons_val_one, cons_val_zero, star_apply, RCLike.star_def, Fin.sum_univ_four, map_zero, mul_zero, map_neg, map_div₀, map_add, hc, map_ofNat, mul_neg, zero_add, map_sub, map_one, neg_mul, map_mul, ne_eq, Fin.reduceEq, not_false_eq_true, one_apply_ne]
    papers3b_omega_ring papers3b_omega_pow ω hω
  · simp only [g32X, Fin.reduceFinMk, Fin.zero_eta, Fin.isValue, Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val, cons_val_one, star_apply, cons_val_zero, RCLike.star_def, Fin.sum_univ_four, map_neg, map_one, mul_neg, mul_one, neg_zero, map_zero, mul_zero, add_zero, ne_eq, Fin.reduceEq, not_false_eq_true, one_apply_ne]
  · simp only [g32X, Fin.reduceFinMk, Fin.mk_one, Fin.isValue, Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val, cons_val_one, star_apply, cons_val_zero, RCLike.star_def, Fin.sum_univ_four, map_zero, mul_zero, map_neg, map_div₀, map_add, hc, map_ofNat, mul_neg, neg_mul, neg_neg, zero_add, map_mul, map_one, map_sub, ne_eq, Fin.reduceEq, not_false_eq_true, one_apply_ne]
    papers3b_omega_ring papers3b_omega_pow ω hω
  · simp only [g32X, Fin.reduceFinMk, Matrix.mul_apply, Fin.isValue, of_apply, cons_val', cons_val_fin_one, cons_val, cons_val_one, star_apply, cons_val_zero, RCLike.star_def, Fin.sum_univ_four, map_zero, mul_zero, map_div₀, map_add, hc, map_ofNat, neg_mul, zero_add, map_neg, mul_neg, ne_eq, Fin.reduceEq, not_false_eq_true, one_apply_ne]
    papers3b_omega_ring papers3b_omega_pow ω hω
  · simp only [g32X, Fin.reduceFinMk, Matrix.mul_apply, Fin.isValue, of_apply, cons_val', cons_val_fin_one, cons_val, cons_val_one, star_apply, RCLike.star_def, Fin.sum_univ_four, cons_val_zero, map_zero, mul_zero, map_neg, map_div₀, map_add, hc, map_ofNat, mul_neg, neg_mul, neg_neg, zero_add, map_sub, map_one, map_mul, one_apply_eq]
    papers3b_omega_ring papers3b_omega_pow ω hω

theorem papers_g32_y_unitary_aux (ω : ℂ) (hω : ω ^ 2 + ω + 1 = 0) :
    g32Y ω ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  have hc := conj_omega ω hω
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [g32Y, Fin.zero_eta, Fin.isValue, Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val_zero, star_apply, RCLike.star_def, Fin.sum_univ_four, map_div₀, map_sub, hc, map_one, map_ofNat, cons_val_one, map_zero, mul_zero, add_zero, cons_val, map_neg, map_add, mul_neg, neg_mul, neg_neg, one_apply_eq]
    papers3b_omega_ring papers3b_omega_pow ω hω
  · simp only [g32Y, Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val_zero, star_apply, cons_val_one, RCLike.star_def, Fin.sum_univ_four, map_zero, mul_zero, map_div₀, map_sub, hc, map_one, map_ofNat, zero_mul, add_zero, cons_val, neg_mul, zero_add, ne_eq, zero_ne_one, not_false_eq_true, one_apply_ne]
    papers3b_omega_ring papers3b_omega_pow ω hω
  · simp only [g32Y, Fin.zero_eta, Fin.isValue, Fin.reduceFinMk, Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val_zero, star_apply, cons_val, cons_val_one, RCLike.star_def, Fin.sum_univ_four, map_div₀, map_sub, map_one, hc, map_ofNat, map_neg, map_add, mul_neg, zero_mul, neg_zero, add_zero, neg_mul, neg_neg, map_zero, mul_zero, ne_eq, Fin.reduceEq, not_false_eq_true, one_apply_ne]
    papers3b_omega_ring papers3b_omega_pow ω hω
  · simp only [g32Y, Fin.zero_eta, Fin.isValue, Fin.reduceFinMk, Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val_zero, star_apply, cons_val, cons_val_one, RCLike.star_def, Fin.sum_univ_four, map_div₀, map_sub, map_one, hc, map_ofNat, map_add, zero_mul, add_zero, map_zero, mul_zero, map_neg, mul_neg, neg_mul, neg_neg, ne_eq, Fin.reduceEq, not_false_eq_true, one_apply_ne]
    papers3b_omega_ring papers3b_omega_pow ω hω
  · simp only [g32Y, Fin.mk_one, Fin.isValue, Fin.zero_eta, Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val_one, cons_val_zero, star_apply, RCLike.star_def, Fin.sum_univ_four, map_div₀, map_sub, hc, map_one, map_ofNat, zero_mul, map_zero, mul_zero, add_zero, cons_val, map_neg, map_add, mul_neg, zero_add, ne_eq, one_ne_zero, not_false_eq_true, one_apply_ne]
    papers3b_omega_ring papers3b_omega_pow ω hω
  · simp only [g32Y, Fin.mk_one, Fin.isValue, Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val_one, cons_val_zero, star_apply, RCLike.star_def, Fin.sum_univ_four, map_zero, mul_zero, map_div₀, map_sub, hc, map_one, map_ofNat, zero_add, cons_val, one_apply_eq]
    papers3b_omega_ring papers3b_omega_pow ω hω
  · simp only [g32Y, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val_one, cons_val_zero, star_apply, cons_val, RCLike.star_def, Fin.sum_univ_four, map_div₀, map_sub, map_one, hc, map_ofNat, zero_mul, map_neg, map_add, mul_neg, zero_add, map_zero, mul_zero, add_zero, ne_eq, Fin.reduceEq, not_false_eq_true, one_apply_ne]
    papers3b_omega_ring papers3b_omega_pow ω hω
  · simp only [g32Y, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val_one, cons_val_zero, star_apply, cons_val, RCLike.star_def, Fin.sum_univ_four, map_div₀, map_sub, map_one, hc, map_ofNat, zero_mul, map_add, zero_add, map_zero, mul_zero, add_zero, map_neg, mul_neg, add_neg_cancel, ne_eq, Fin.reduceEq, not_false_eq_true, one_apply_ne]
  · simp only [g32Y, Fin.reduceFinMk, Fin.zero_eta, Fin.isValue, Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val, cons_val_one, cons_val_zero, star_apply, RCLike.star_def, Fin.sum_univ_four, map_div₀, map_sub, hc, map_one, map_ofNat, map_zero, mul_zero, add_zero, map_neg, map_add, mul_neg, neg_mul, neg_neg, zero_mul, neg_zero, ne_eq, Fin.reduceEq, not_false_eq_true, one_apply_ne]
    papers3b_omega_ring papers3b_omega_pow ω hω
  · simp only [g32Y, Fin.reduceFinMk, Fin.mk_one, Fin.isValue, Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val, cons_val_one, cons_val_zero, star_apply, RCLike.star_def, Fin.sum_univ_four, map_zero, mul_zero, map_div₀, map_sub, hc, map_one, map_ofNat, neg_mul, zero_add, zero_mul, add_zero, ne_eq, Fin.reduceEq, not_false_eq_true, one_apply_ne]
    papers3b_omega_ring papers3b_omega_pow ω hω
  · simp only [g32Y, Fin.reduceFinMk, Matrix.mul_apply, Fin.isValue, of_apply, cons_val', cons_val_fin_one, cons_val, cons_val_one, cons_val_zero, star_apply, RCLike.star_def, Fin.sum_univ_four, map_div₀, map_sub, map_one, hc, map_ofNat, map_neg, map_add, mul_neg, neg_mul, neg_neg, map_zero, mul_zero, add_zero, one_apply_eq]
    papers3b_omega_ring papers3b_omega_pow ω hω
  · simp only [g32Y, Fin.reduceFinMk, Matrix.mul_apply, Fin.isValue, of_apply, cons_val', cons_val_fin_one, cons_val, cons_val_one, cons_val_zero, star_apply, RCLike.star_def, Fin.sum_univ_four, map_div₀, map_sub, map_one, hc, map_ofNat, map_add, neg_mul, map_zero, mul_zero, add_zero, map_neg, mul_neg, zero_mul, neg_zero, ne_eq, Fin.reduceEq, not_false_eq_true, one_apply_ne]
    papers3b_omega_ring papers3b_omega_pow ω hω
  · simp only [g32Y, Fin.reduceFinMk, Fin.zero_eta, Fin.isValue, Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val, cons_val_one, star_apply, cons_val_zero, RCLike.star_def, Fin.sum_univ_four, map_div₀, map_sub, hc, map_one, map_ofNat, map_zero, mul_zero, add_zero, map_neg, map_add, mul_neg, zero_mul, neg_zero, neg_mul, neg_neg, ne_eq, Fin.reduceEq, not_false_eq_true, one_apply_ne]
    papers3b_omega_ring papers3b_omega_pow ω hω
  · simp only [g32Y, Fin.reduceFinMk, Fin.mk_one, Fin.isValue, Matrix.mul_apply, of_apply, cons_val', cons_val_fin_one, cons_val, cons_val_one, star_apply, cons_val_zero, RCLike.star_def, Fin.sum_univ_four, map_zero, mul_zero, map_div₀, map_sub, hc, map_one, map_ofNat, zero_add, zero_mul, add_zero, neg_mul, add_neg_cancel, ne_eq, Fin.reduceEq, not_false_eq_true, one_apply_ne]
  · simp only [g32Y, Fin.reduceFinMk, Matrix.mul_apply, Fin.isValue, of_apply, cons_val', cons_val_fin_one, cons_val, cons_val_one, star_apply, cons_val_zero, RCLike.star_def, Fin.sum_univ_four, map_div₀, map_sub, map_one, hc, map_ofNat, map_neg, map_add, mul_neg, zero_mul, neg_zero, add_zero, map_zero, mul_zero, ne_eq, Fin.reduceEq, not_false_eq_true, one_apply_ne]
    papers3b_omega_ring papers3b_omega_pow ω hω
  · simp only [g32Y, Fin.reduceFinMk, Matrix.mul_apply, Fin.isValue, of_apply, cons_val', cons_val_fin_one, cons_val, cons_val_one, star_apply, RCLike.star_def, Fin.sum_univ_four, cons_val_zero, map_div₀, map_sub, map_one, hc, map_ofNat, map_add, map_zero, mul_zero, add_zero, map_neg, mul_neg, neg_mul, neg_neg, one_apply_eq]
    papers3b_omega_ring papers3b_omega_pow ω hω

end HodgeLean.Papers
