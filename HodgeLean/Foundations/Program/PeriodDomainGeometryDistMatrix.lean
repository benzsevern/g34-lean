module

public import Mathlib.Analysis.Matrix.Order

@[expose] public section

/-!
# Track D1b: positivity of the Hilbert--Schmidt trace for a positive Gram matrix

For a positive definite matrix `N`, `tr(N⁻¹ Aᴴ N A)` is the Hilbert--Schmidt norm of `A` for
the inner product with Gram matrix `N`: writing `N = S²` with `S = √N`, it equals
`tr(Mᴴ M)` for `M = S A S⁻¹`, positive when `A ≠ 0`.
-/

noncomputable section

open Matrix
open scoped ComplexOrder MatrixOrder

namespace HodgeLean.Foundations.Program

/-- `tr(N⁻¹ Aᴴ N A)` is the squared Hilbert--Schmidt norm of `S A S⁻¹`, `S = √N`, and is
positive for `A ≠ 0`.
Source: Horn--Johnson, *Matrix Analysis*, §7.2 (square roots of positive definite matrices)
and §5.6 (the Frobenius norm). -/
theorem PeriodDomainGeometryDist_trace_pos {k : ℕ} {N A : Matrix (Fin k) (Fin k) ℂ}
    (hN : N.PosDef) (hA : A ≠ 0) : 0 < (N⁻¹ * Aᴴ * N * A).trace.re := by
  set S := CFC.sqrt N with hSdef
  have hS0 : 0 ≤ S := CFC.sqrt_nonneg N
  have hSsa : Sᴴ = S := (IsSelfAdjoint.of_nonneg hS0).star_eq
  have hSS : S * S = N := CFC.sqrt_mul_sqrt_self N hN.posSemidef.nonneg
  have hNu : IsUnit N := hN.isUnit
  have hSu : IsUnit S := isUnit_of_mul_isUnit_left (hSS ▸ hNu)
  have hSd : IsUnit S.det := (isUnit_iff_isUnit_det S).mp hSu
  have hNinv : N⁻¹ = S⁻¹ * S⁻¹ := by rw [← hSS, Matrix.mul_inv_rev]
  set M := S * A * S⁻¹ with hM
  have hMh : Mᴴ = S⁻¹ * Aᴴ * S := by
    rw [hM, conjTranspose_mul, conjTranspose_mul, conjTranspose_nonsing_inv, hSsa,
      Matrix.mul_assoc]
  have htr : (N⁻¹ * Aᴴ * N * A).trace = (Mᴴ * M).trace := by
    rw [hMh, hM, hNinv, ← hSS]
    have h1 : S⁻¹ * Aᴴ * S * (S * A * S⁻¹) = (S⁻¹ * Aᴴ * S * S * A) * S⁻¹ := by
      simp only [Matrix.mul_assoc]
    rw [h1, trace_mul_comm (S⁻¹ * Aᴴ * S * S * A) S⁻¹]
    simp only [Matrix.mul_assoc]
  have hM0 : M ≠ 0 := by
    intro h
    apply hA
    have : S⁻¹ * M * S = A := by
      rw [hM, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ hSd, Matrix.mul_one,
        ← Matrix.mul_assoc, nonsing_inv_mul _ hSd, Matrix.one_mul]
    rw [← this, h, Matrix.mul_zero, Matrix.zero_mul]
  have hnn : 0 ≤ (Mᴴ * M).trace := (posSemidef_conjTranspose_mul_self M).trace_nonneg
  have hne : (Mᴴ * M).trace ≠ 0 := fun h ↦ hM0 (trace_conjTranspose_mul_self_eq_zero_iff.mp h)
  rw [htr]
  exact (Complex.pos_iff.mp (lt_of_le_of_ne hnn hne.symm)).1

/-- The Hilbert--Schmidt expression is invariant under a change of basis: replacing the Gram
matrix `N` by `Rᴴ N R` and `A` by `P A R`, with `R = P⁻¹`, leaves `tr(N⁻¹ Aᴴ N A)` unchanged.
Source: Horn--Johnson, *Matrix Analysis*, §1.3 (similarity) and §4.5 (congruence). -/
theorem PeriodDomainGeometryDist_trace_congr {k : ℕ} (N A P R : Matrix (Fin k) (Fin k) ℂ)
    (hRP : R * P = 1) (hPR : P * R = 1) :
    ((Rᴴ * N * R)⁻¹ * (P * A * R)ᴴ * (Rᴴ * N * R) * (P * A * R)).trace =
      (N⁻¹ * Aᴴ * N * A).trace := by
  have hRi : R⁻¹ = P := Matrix.inv_eq_left_inv hPR
  have hRhi : (Rᴴ)⁻¹ = Pᴴ := by
    apply Matrix.inv_eq_left_inv
    rw [← conjTranspose_mul, hRP, conjTranspose_one]
  have hPhRh : Pᴴ * Rᴴ = 1 := by rw [← conjTranspose_mul, hRP, conjTranspose_one]
  have hinv : (Rᴴ * N * R)⁻¹ = P * N⁻¹ * Pᴴ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hRi, hRhi, Matrix.mul_assoc]
  rw [hinv, conjTranspose_mul, conjTranspose_mul]
  have h : P * N⁻¹ * Pᴴ * (Rᴴ * (Aᴴ * Pᴴ)) * (Rᴴ * N * R) * (P * A * R) =
      P * (N⁻¹ * Aᴴ * N * A * R) := by
    have e1 : P * N⁻¹ * Pᴴ * (Rᴴ * (Aᴴ * Pᴴ)) * (Rᴴ * N * R) * (P * A * R) =
        P * N⁻¹ * (Pᴴ * Rᴴ) * Aᴴ * (Pᴴ * Rᴴ) * N * (R * P) * A * R := by
      simp only [Matrix.mul_assoc]
    rw [e1, hPhRh, hRP]
    simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [h, trace_mul_comm]
  simp only [Matrix.mul_assoc, hRP, Matrix.mul_one]

end HodgeLean.Foundations.Program
