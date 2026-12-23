module

public import HodgeLean.Foundations.Program.G32GroupDefs
public import HodgeLean.Papers.G32CocycleDefs
public import HodgeLean.Papers.PapersArithmetic
public import HodgeLean.Papers.PapersArithmeticProofs
public import HodgeLean.Papers.QS3ClassData
public meta import Lean
public import HodgeLean.Papers.G32GeneratorUnitarity

@[expose] public section






namespace HodgeLean.Papers

open Polynomial Matrix

local notation "C" => Polynomial.C
open scoped Kronecker

/-- The square of `y`, reduced modulo `ω² + ω + 1`. -/
theorem papers3b_y_sq {K : Type*} [Field K] [CharZero K] (ω : K) (hω : ω ^ 2 + ω + 1 = 0) :
    g32Y ω * g32Y ω =
      !![-(ω + 2) / 3, 0, (ω + 2) / 3, (ω + 2) / 3;
         0, -(ω + 2) / 3, (ω - 1) / 3, (1 - ω) / 3;
         (ω - 1) / 3, (ω + 2) / 3, (ω - 1) / 3, 0;
         (ω - 1) / 3, -(ω + 2) / 3, 0, (ω - 1) / 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [g32Y, Matrix.mul_apply, Fin.sum_univ_four] <;>
    papers3b_omega_ring papers3b_omega_pow ω hω

/-- `r₁ r₂ x = y²`. -/
theorem papers3b_r1r2x {K : Type*} [Field K] [CharZero K] (ω : K) (hω : ω ^ 2 + ω + 1 = 0) :
    g32R1 ω * g32R2 ω * g32X ω = g32Y ω * g32Y ω := by
  rw [papers3b_y_sq ω hω]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [g32R1, g32R2, g32X, Matrix.mul_apply, Fin.sum_univ_four] <;>
    papers3b_omega_ring papers3b_omega_pow ω hω

/-- `y³ = 1`. -/
theorem papers3b_y_cube {K : Type*} [Field K] [CharZero K] (ω : K) (hω : ω ^ 2 + ω + 1 = 0) :
    g32Y ω * g32Y ω * g32Y ω = 1 := by
  rw [papers3b_y_sq ω hω]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [g32Y, Matrix.mul_apply, Fin.sum_univ_four] <;>
    papers3b_omega_ring papers3b_omega_pow ω hω

theorem papers_g32_tuple_prod_aux {K : Type*} [Field K] [CharZero K] (ω : K) (hω : ω ^ 2 + ω + 1 = 0) :
    g32R1 ω * g32R2 ω * g32X ω * g32Y ω = 1 := by
  rw [papers3b_r1r2x ω hω, papers3b_y_cube ω hω]

theorem papers_g32_r1_charpoly_aux {K : Type*} [Field K] [CharZero K] (ω : K) (hω : ω ^ 2 + ω + 1 = 0) :
    (g32R1 ω).charpoly = (X - C ω) * (X - 1) ^ 3 := by
  have : Infinite K := CharZero.infinite K
  apply Polynomial.funext
  intro x
  rw [Matrix.eval_charpoly]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, g32R1, Fin.succAbove]
  papers3b_omega_ring papers3b_omega_pow ω hω

theorem papers_g32_r2_charpoly_aux {K : Type*} [Field K] [CharZero K] (ω : K) (hω : ω ^ 2 + ω + 1 = 0) :
    (g32R2 ω).charpoly = (X - C (ω ^ 2)) * (X - 1) ^ 3 := by
  have : Infinite K := CharZero.infinite K
  apply Polynomial.funext
  intro x
  rw [Matrix.eval_charpoly]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, g32R2, Fin.succAbove]
  papers3b_omega_ring papers3b_omega_pow ω hω

/-- The square of `x`, reduced modulo `ω² + ω + 1`. -/
theorem papers3b_x_sq {K : Type*} [Field K] [CharZero K] (ω : K) (hω : ω ^ 2 + ω + 1 = 0) :
    g32X ω * g32X ω = !![1, 0, 0, 0; 0, 0, ω, 0; 0, -ω - 1, 0, 0; 0, 0, 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [g32X, Matrix.mul_apply, Fin.sum_univ_four] <;>
    papers3b_omega_ring papers3b_omega_pow ω hω

theorem papers_g32_x_sq_aux {K : Type*} [Field K] [CharZero K] (ω : K) (hω : ω ^ 2 + ω + 1 = 0) :
    (g32X ω * g32X ω).charpoly = (X - 1) ^ 2 * (X + 1) ^ 2 ∧ g32X ω ^ 4 = 1 := by
  have : Infinite K := CharZero.infinite K
  constructor
  · rw [papers3b_x_sq ω hω]
    apply Polynomial.funext
    intro x
    rw [Matrix.eval_charpoly]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    papers3b_omega_ring papers3b_omega_pow ω hω
  · rw [show g32X ω ^ 4 = (g32X ω * g32X ω) * (g32X ω * g32X ω) by noncomm_ring, papers3b_x_sq ω hω]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;>
      papers3b_omega_ring papers3b_omega_pow ω hω

theorem papers_g32_y_charpoly_aux {K : Type*} [Field K] [CharZero K] (ω : K) (hω : ω ^ 2 + ω + 1 = 0) :
    (g32Y ω).charpoly = (X - C ω) ^ 2 * (X - C (ω ^ 2)) ^ 2 ∧ g32Y ω ^ 3 = 1 ∧ g32Y ω ≠ 1 := by
  have : Infinite K := CharZero.infinite K
  refine ⟨?_, by rw [pow_three', papers3b_y_cube ω hω], ?_⟩
  · apply Polynomial.funext
    intro x
    rw [Matrix.eval_charpoly]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, g32Y, Fin.succAbove]
    papers3b_omega_ring papers3b_omega_pow ω hω
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [g32Y] at h00
    have h4 : ω = 4 := by linear_combination 3 * h00
    rw [h4] at hω
    norm_num at hω

theorem papers_g32_r1_det_aux {K : Type*} [Field K] [CharZero K] (ω : K) (hω : ω ^ 2 + ω + 1 = 0) :
    (g32R1 ω).det = ω := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, g32R1, Fin.succAbove]
  papers3b_omega_ring papers3b_omega_pow ω hω

end HodgeLean.Papers
