module

public import HodgeLean.Foundations.Library.IntegralOrthogonalMatrices
public import Mathlib.Tactic

@[expose] public section

/-! # The integral Gram form of the retained G32 lattice

Coordinates are the four lattice basis vectors followed by their multiples by ω.
The matrix is six times the real part of the standard Hermitian pairing.
-/

namespace HodgeLean.Foundations.Program

open Matrix

/-- Integral Gram matrix in the ordered basis `(P, ωP)`. -/
def g32LatticeGram : Matrix (Fin 8) (Fin 8) ℤ :=
  !![6, 3, 3, 0, -3, -3, -3, 0;
     3, 6, 3, 3, 0, -3, 0, -3;
     3, 3, 6, 0, 0, -3, -3, 0;
     0, 3, 0, 6, 0, 0, 0, -3;
     -3, 0, 0, 0, 6, 3, 3, 0;
     -3, -3, -3, 0, 3, 6, 3, 3;
     -3, 0, -3, 0, 3, 3, 6, 0;
     0, -3, 0, -3, 0, 3, 0, 6]

set_option maxHeartbeats 400000 in
/-- An exact sum of squares establishes positivity of the lattice form. -/
theorem g32LatticeGram_posDef : g32LatticeGram.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro x hx
    have hid : 120 * (x ⬝ᵥ g32LatticeGram *ᵥ x) =
        180 * (2*x 0 + x 1 + x 2 - x 4 - x 5 - x 6)^2 +
        60 * (3*x 1 + x 2 + 2*x 3 + x 4 - x 5 + x 6 - 2*x 7)^2 +
        30 * (4*x 2 - x 3 + x 4 - x 5 - 2*x 6 + x 7)^2 +
        18 * (5*x 3 - x 4 + x 5 - 2*x 6 - x 7)^2 +
        12 * (6*x 4 + 4*x 5 + 2*x 6 + x 7)^2 +
        60 * (2*x 5 + x 6 + 2*x 7)^2 +
        180 * (x 6)^2 +
        180 * (x 7)^2 := by
      simp only [g32LatticeGram, dotProduct, Matrix.mulVec, Fin.sum_univ_succ]
      norm_num <;> ring
    by_contra h
    have hle : x ⬝ᵥ g32LatticeGram *ᵥ x ≤ 0 := le_of_not_gt h
    have hn0 := sq_nonneg (2*x 0 + x 1 + x 2 - x 4 - x 5 - x 6)
    have hn1 := sq_nonneg (3*x 1 + x 2 + 2*x 3 + x 4 - x 5 + x 6 - 2*x 7)
    have hn2 := sq_nonneg (4*x 2 - x 3 + x 4 - x 5 - 2*x 6 + x 7)
    have hn3 := sq_nonneg (5*x 3 - x 4 + x 5 - 2*x 6 - x 7)
    have hn4 := sq_nonneg (6*x 4 + 4*x 5 + 2*x 6 + x 7)
    have hn5 := sq_nonneg (2*x 5 + x 6 + 2*x 7)
    have hn6 := sq_nonneg (x 6)
    have hn7 := sq_nonneg (x 7)
    have hz0 : 2*x 0 + x 1 + x 2 - x 4 - x 5 - x 6 = 0 := by
      apply sq_eq_zero_iff.mp
      linarith only [hid, hle, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7]
    have hz1 : 3*x 1 + x 2 + 2*x 3 + x 4 - x 5 + x 6 - 2*x 7 = 0 := by
      apply sq_eq_zero_iff.mp
      linarith only [hid, hle, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7]
    have hz2 : 4*x 2 - x 3 + x 4 - x 5 - 2*x 6 + x 7 = 0 := by
      apply sq_eq_zero_iff.mp
      linarith only [hid, hle, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7]
    have hz3 : 5*x 3 - x 4 + x 5 - 2*x 6 - x 7 = 0 := by
      apply sq_eq_zero_iff.mp
      linarith only [hid, hle, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7]
    have hz4 : 6*x 4 + 4*x 5 + 2*x 6 + x 7 = 0 := by
      apply sq_eq_zero_iff.mp
      linarith only [hid, hle, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7]
    have hz5 : 2*x 5 + x 6 + 2*x 7 = 0 := by
      apply sq_eq_zero_iff.mp
      linarith only [hid, hle, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7]
    have hz6 : x 6 = 0 := by
      apply sq_eq_zero_iff.mp
      linarith only [hid, hle, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7]
    have hz7 : x 7 = 0 := by
      apply sq_eq_zero_iff.mp
      linarith only [hid, hle, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7]
    apply hx
    funext i
    change x i = 0
    fin_cases i
    · change x 0 = 0
      linarith only [hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz7]
    · change x 1 = 0
      linarith only [hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz7]
    · change x 2 = 0
      linarith only [hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz7]
    · change x 3 = 0
      linarith only [hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz7]
    · change x 4 = 0
      linarith only [hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz7]
    · change x 5 = 0
      linarith only [hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz7]
    · change x 6 = 0
      linarith only [hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz7]
    · change x 7 = 0
      linarith only [hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz7]

/-- Application of integral isometry finiteness to the retained lattice form. -/
theorem g32LatticeGram_isometries_finite :
    {M : Matrix (Fin 8) (Fin 8) ℤ | M.transpose * g32LatticeGram * M = g32LatticeGram}.Finite :=
  Matrix.finite_setOf_transpose_mul_mul_eq g32LatticeGram_posDef

end HodgeLean.Foundations.Program
