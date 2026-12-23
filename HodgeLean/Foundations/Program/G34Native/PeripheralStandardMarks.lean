module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardDeltaMap

@[expose] public section

/-! # The indexed marks of the arbitrary-rank standard sphere model -/

set_option maxHeartbeats 400000
noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

/-- The equally spaced finite marks followed by the puncture at infinity. -/
def peripheralStandardBranch (n : ℕ) (i : Fin (n + 2)) : OnePoint ℂ :=
  if h : i.val < n + 1 then ((peripheralStandardMark n ⟨i.val, h⟩ : ℂ) : OnePoint ℂ)
  else OnePoint.infty

/-- All indexed standard marks are distinct. -/
theorem peripheral_standard_branch_injective (n : ℕ) :
    Function.Injective (peripheralStandardBranch n) := by
  intro i j hij
  by_cases hi : i.val < n + 1
  · by_cases hj : j.val < n + 1
    · simp only [peripheralStandardBranch, dif_pos hi, dif_pos hj] at hij
      have h := Complex.ofReal_injective (OnePoint.coe_injective hij)
      apply Fin.ext
      have hv : (i.val : ℝ) = (j.val : ℝ) := by
        dsimp [peripheralStandardMark] at h
        linarith
      exact_mod_cast hv
    · simp only [peripheralStandardBranch, dif_pos hi, dif_neg hj] at hij
      exact False.elim (OnePoint.coe_ne_infty _ hij)
  · by_cases hj : j.val < n + 1
    · simp only [peripheralStandardBranch, dif_neg hi, dif_pos hj] at hij
      exact False.elim (OnePoint.coe_ne_infty _ hij.symm)
    · apply Fin.ext
      omega

/-- An arc crossing point is never one of the finite marks. -/
theorem peripheral_standard_waist_ne_mark (n : ℕ) (i : Fin (n + 2)) (j : Fin (n + 1)) :
    peripheralStandardWaist n i ≠ peripheralStandardMark n j := by
  intro h
  have hv : 2 * (i.val : ℝ) = 2 * (j.val : ℝ) + 1 := by
    dsimp [peripheralStandardWaist, peripheralStandardMark] at h
    linarith
  have hn : 2 * i.val = 2 * j.val + 1 := by exact_mod_cast hv
  omega

#print axioms peripheral_standard_waist_ne_mark
#print axioms peripheralStandardBranch
#print axioms peripheral_standard_branch_injective

end HodgeLean.Foundations.Program.G34Native
