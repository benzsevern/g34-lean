module

public import HodgeLean.Foundations.Program.G34Native.SmoothCapLocalOrientation

@[expose] public section

/-! # Alternating face weights in the oriented dual-spoke calculation -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The dual ray followed by its ordered face edge has the negative boundary
orientation. The alternating face coefficient occurs exactly once.
Source: Hatcher, Algebraic Topology, §3.3, oriented dual cells. -/
theorem triangle_dual_face_orientation (a b c : ℂ) (k : Fin 3) :
    b3_orient ℂ
        ((a + b + c) / 3 -
          (![b + c, a + c, a + b] k) / 2)
        (![c - b, c - a, b - a] k) =
      (-1 : ℝ) ^ (k.val + 1) * b3_orient ℂ (b - a) (c - a) / 3 := by
  fin_cases k
  all_goals
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Fin.val_zero, Fin.val_one, Fin.reduceFinMk]
    conv_lhs => rw [hga_b3_orient_complex]
    conv_rhs => rw [hga_b3_orient_complex]
    simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im, Complex.div_re, Complex.div_im,
      Complex.add_re, Complex.add_im]
    norm_num [Complex.normSq]
    ring

/-- Including the alternating boundary coefficient makes every face contribution
negative for a positively oriented triangle. This detects either a reversed
crossing order or an extra middle-face sign. -/
theorem positive_triangle_dual_face_signed_sign (a b c : ℂ)
    (h : 0 < b3_orient ℂ (b - a) (c - a)) (k : Fin 3) :
    (-1 : ℤ) ^ k.val *
        (SignType.sign (b3_orient ℂ
          ((a + b + c) / 3 - (![b + c, a + c, a + b] k) / 2)
          (![c - b, c - a, b - a] k)) : ℤ) = -1 := by
  rw [triangle_dual_face_orientation]
  have hp : 0 < b3_orient ℂ (b - a) (c - a) / 3 := div_pos h (by norm_num)
  have hn : -(b3_orient ℂ (b - a) (c - a) / 3) < 0 := neg_neg_of_pos hp
  fin_cases k <;> norm_num only [Fin.val_zero, Fin.val_one, Fin.reduceFinMk,
    zero_add, one_add_one_eq_two, pow_one, pow_succ, pow_zero, one_mul, neg_mul,
    neg_neg, neg_div, mul_neg, neg_one_mul] <;>
    simp [sign_pos hp, sign_neg hn]

end HodgeLean.Foundations.Program.G34Native
