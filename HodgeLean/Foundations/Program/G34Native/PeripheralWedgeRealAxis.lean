module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardTriangles

@[expose] public section

/-! # Real-axis coordinates inside a finite wedge -/

set_option maxHeartbeats 400000
noncomputable section
open Convexity
namespace HodgeLean.Foundations.Program.G34Native

/-- A wedge point on the real axis has its usual affine coordinate between the endpoints. -/
theorem peripheral_wedge_real_coordinate (u v x : ℝ) (a : StdSimplex ℝ (Fin 3))
    (h : hg5_wedge u v a = (x : ℂ)) : x = u + (v - u) * a.weights 1 := by
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  simp only [hg5_wedge_apply, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.ofReal_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add,
    Complex.add_re, Complex.mul_re, sub_zero] at him hre
  have hd : a.weights 0 - a.weights 2 = 0 := by linarith
  rw [hd, abs_zero] at hre
  linarith

/-- A finite A-wedge away from its apex misses every standard finite mark. -/
theorem peripheral_standard_wedge_A_no_mark (n : ℕ) (i : Fin (n + 2))
    (hi : i.val < n + 1) (a : StdSimplex ℝ (Fin 3)) (ha : a.weights 1 < 1)
    (j : Fin (n + 1)) :
    hg5_wedge (peripheralStandardWaist n i) (peripheralStandardMark n ⟨i.val, hi⟩) a ≠
      (peripheralStandardMark n j : ℂ) := by
  intro h
  have he := peripheral_wedge_real_coordinate _ _ _ a h
  have h0 := a.weights_nonneg 1
  dsimp [peripheralStandardWaist, peripheralStandardMark] at he
  have he' : 2 * (j.val : ℝ) = 2 * (i.val : ℝ) - 1 + a.weights 1 := by
    nlinarith only [he]
  rcases lt_or_ge j.val i.val with hji | hij
  · have hj' : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast hji
    linarith
  · have hi' : (i.val : ℝ) ≤ j.val := by exact_mod_cast hij
    linarith

/-- A finite B-wedge away from its apex misses every standard finite mark. -/
theorem peripheral_standard_wedge_B_no_mark (n : ℕ) (i : Fin (n + 2))
    (hi : i.val < n + 1) (a : StdSimplex ℝ (Fin 3)) (ha : a.weights 1 < 1)
    (j : Fin (n + 1)) :
    hg5_wedge (peripheralStandardWaist n (finRotate (n + 2) i))
      (peripheralStandardMark n ⟨i.val, hi⟩) a ≠ (peripheralStandardMark n j : ℂ) := by
  intro h
  have he := peripheral_wedge_real_coordinate _ _ _ a h
  have h0 := a.weights_nonneg 1
  have hrot : (finRotate (n + 2) i).val = i.val + 1 := by
    rw [hg_finRotate_val]; split_ifs <;> omega
  dsimp [peripheralStandardWaist, peripheralStandardMark] at he
  rw [hrot, Nat.cast_add, Nat.cast_one] at he
  have he' : 2 * (j.val : ℝ) = 2 * (i.val : ℝ) + 1 - a.weights 1 := by
    nlinarith only [he]
  rcases lt_or_ge i.val j.val with hij | hji
  · have hi' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hij
    linarith
  · have hj' : (j.val : ℝ) ≤ i.val := by exact_mod_cast hji
    linarith

#print axioms peripheral_wedge_real_coordinate
#print axioms peripheral_standard_wedge_A_no_mark
#print axioms peripheral_standard_wedge_B_no_mark
end HodgeLean.Foundations.Program.G34Native
