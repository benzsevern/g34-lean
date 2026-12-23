module

public import HodgeLean.Foundations.Program.G34Native.PrintedReflectionGroup

@[expose] public section

/-! # Spanning and connectedness certificates for the printed roots -/
set_option maxHeartbeats 400000
noncomputable section
open HodgeLean.Papers
namespace HodgeLean.Foundations.Program.G34Native

/-- The bilinear pairing with the conjugated printed root.
Source: G34 v1.5, Appendix A, the standard Hermitian form. -/
def printedRootPair (i j : Fin 10) : ℂ :=
  ∑ k, g34h_root (-1 - skelg34_omega) i k * g34h_root skelg34_omega j k

/-- Every root is joined to the first root by a nonzero Hermitian pairing.
Source: direct evaluation of G34 v1.5, Appendix A. -/
theorem printedRootPair_product (i : Fin 10) :
    printedRootPair 0 i * printedRootPair i 0 =
      (![36, 3, 3, 9, 9, 9, 3, 9, 3, 3] i : ℂ) := by
  have h2 : skelg34_omega ^ 2 = -skelg34_omega - 1 := by
    linear_combination g34h_omega_sq_add
  have h3 : skelg34_omega ^ 3 = 1 := by
    linear_combination (skelg34_omega - 1) * g34h_omega_sq_add
  have h4 : skelg34_omega ^ 4 = skelg34_omega := by
    rw [pow_succ, h3, one_mul]
  fin_cases i <;> norm_num [printedRootPair, g34h_root, Fin.sum_univ_six] <;>
    ring_nf <;> simp only [h2, h3, h4] <;> ring

/-- Neither orientation of these pairings vanishes.
Source: `printedRootPair_product`. -/
theorem printedRootPair_nonzero (i : Fin 10) :
    printedRootPair 0 i ≠ 0 ∧ printedRootPair i 0 ≠ 0 := by
  have h : printedRootPair 0 i * printedRootPair i 0 ≠ 0 := by
    rw [printedRootPair_product]
    fin_cases i <;> norm_num
  exact mul_ne_zero_iff.mp h

/-- Explicit coordinates in six of the ten printed roots.
Source: direct inversion of the root matrix in G34 v1.5, Appendix A. -/
theorem printedRoot_expansion (x : Fin 6 → ℂ) :
    x = (skelg34_omega * x 4) • g34h_root skelg34_omega 0 +
      (-skelg34_omega * x 3 + x 4) • g34h_root skelg34_omega 1 +
      (((1 + 2 * skelg34_omega) * x 0 + (1 - skelg34_omega) * x 1 +
        (1 - skelg34_omega) * x 2 + (-2 - skelg34_omega) * x 3 +
        (1 - skelg34_omega) * x 4 + (1 - skelg34_omega) * x 5) / 3) •
          g34h_root skelg34_omega 2 +
      (((1 - skelg34_omega) * x 0 + (-2 - skelg34_omega) * x 1 +
        (1 - skelg34_omega) * x 2 + (1 + 2 * skelg34_omega) * x 3 +
        (-2 - 4 * skelg34_omega) * x 4 + (-2 - skelg34_omega) * x 5) / 3) •
          g34h_root skelg34_omega 6 +
      (x 0 + skelg34_omega * x 3 + (-1 - skelg34_omega) * x 4) •
        g34h_root skelg34_omega 8 +
      (((-1 + skelg34_omega) * x 0 + (2 + skelg34_omega) * x 1 +
        (-1 + skelg34_omega) * x 2 + (-1 - 2 * skelg34_omega) * x 3 +
        (-1 + skelg34_omega) * x 4 + (-1 + skelg34_omega) * x 5) / 3) •
          g34h_root skelg34_omega 9 := by
  have h2 : skelg34_omega ^ 2 = -skelg34_omega - 1 := by
    linear_combination g34h_omega_sq_add
  funext k
  fin_cases k <;> norm_num [g34h_root, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
    ring_nf <;> rw [h2] <;> ring

end HodgeLean.Foundations.Program.G34Native
