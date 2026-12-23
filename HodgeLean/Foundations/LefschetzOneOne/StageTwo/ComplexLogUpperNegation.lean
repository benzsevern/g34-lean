module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo

/-- Negating a point in the upper half-plane subtracts the positive half-turn from its principal logarithm.
Source: Mathlib Complex.arg_neg_eq_arg_sub_pi_of_im_pos; Voisin I, Theorem 11.31. -/
theorem complexLog_neg_im_pos {z : ℂ} (hz : 0 < z.im) :
    Complex.log (-z) = Complex.log z - (Real.pi : ℂ) * Complex.I := by
  simp only [Complex.log, norm_neg, Complex.arg_neg_eq_arg_sub_pi_of_im_pos hz,
    Complex.ofReal_sub]
  ring

#print axioms complexLog_neg_im_pos
end HodgeLean.Foundations.LefschetzOneOne.StageTwo
