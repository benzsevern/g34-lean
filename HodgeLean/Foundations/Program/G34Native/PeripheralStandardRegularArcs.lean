module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardMarks

@[expose] public section

/-! # Regularity of all standard arcs -/

set_option maxHeartbeats 400000
noncomputable section
open Complex Convexity

namespace HodgeLean.Foundations.Program.G34Native

/-- The entire standard arc, including both regular endpoints, avoids every standard mark. -/
theorem peripheral_standard_arc_avoids (n : ℕ) (i : Fin (n + 2)) (t : unitInterval) :
    peripheralStandardArc n i t ∉ Set.range (peripheralStandardBranch n) := by
  rintro ⟨j, hj⟩
  simp only [peripheralStandardArc, hg5_face_apply, ContinuousMap.comp_apply,
    ContinuousMap.coe_mk] at hj
  by_cases hjf : j.val < n + 1
  · simp only [peripheralStandardBranch, dif_pos hjf] at hj
    have he := OnePoint.coe_injective hj
    rw [hg5_wedge_face1] at he
    have him := congrArg Complex.im he
    have hre := congrArg Complex.re he
    simp only [ofReal_im, add_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one,
      zero_add] at him
    have ht : (t : ℝ) = 1 / 2 := by linarith
    have hreal : peripheralStandardMark n ⟨j.val, hjf⟩ =
        -11 / 2 + (peripheralStandardWaist n i + 11 / 2) * (1 - |1 - 2 * (t : ℝ)|) := by
      simpa only [ofReal_re, add_re, mul_re, ofReal_im, I_re, I_im, mul_zero,
        zero_mul, sub_zero, add_zero] using hre
    rw [ht] at hreal
    norm_num at hreal
    exact peripheral_standard_waist_ne_mark n i ⟨j.val, hjf⟩ (by linarith)
  · simp only [peripheralStandardBranch, dif_neg hjf] at hj
    exact OnePoint.coe_ne_infty _ hj.symm

#print axioms peripheral_standard_arc_avoids

end HodgeLean.Foundations.Program.G34Native
