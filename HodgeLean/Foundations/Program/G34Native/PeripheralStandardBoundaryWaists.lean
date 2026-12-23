module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardIntervalAnnulus

@[expose] public section

/-! # Boundary circles through the two endpoint waists -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The midpoint radius meets the real axis at the two literal endpoint waists,
including the last regular waist when the block reaches the final finite mark. -/
theorem peripheral_standard_boundary_waists (n : ℕ) (a b : Fin (n + 1)) :
    peripheralStandardIntervalCenter n a b -
      ((peripheralStandardIntervalRadius a b + 1 / 2 : ℝ) : ℂ) =
        (peripheralStandardWaist n a.castSucc : ℂ) ∧
    peripheralStandardIntervalCenter n a b +
      ((peripheralStandardIntervalRadius a b + 1 / 2 : ℝ) : ℂ) =
        (peripheralStandardWaist n b.succ : ℂ) := by
  simp only [peripheralStandardIntervalCenter, peripheralStandardIntervalRadius,
    peripheralStandardMark, peripheralStandardWaist, Fin.val_castSucc, Fin.val_succ]
  push_cast
  constructor <;> ring

/-- The entire open unit gap between the block and the exterior marks avoids
all punctures in the full standard sphere, independently of the chosen twist radii. -/
theorem peripheral_standard_boundary_gap_avoids (n : ℕ) (a b : Fin (n + 1))
    (z : ℂ) (hin : peripheralStandardIntervalRadius a b <
      ‖z - peripheralStandardIntervalCenter n a b‖)
    (hout : ‖z - peripheralStandardIntervalCenter n a b‖ <
      peripheralStandardIntervalRadius a b + 1) :
    (z : OnePoint ℂ) ∉ Set.range (peripheralStandardBranch n) := by
  rintro ⟨j, hj⟩
  by_cases h : j.val < n + 1
  · rw [peripheralStandardBranch, dif_pos h] at hj
    have he := OnePoint.coe_injective hj
    subst z
    let k : Fin (n + 1) := ⟨j.val, h⟩
    by_cases hk : a ≤ k ∧ k ≤ b
    · have hd := peripheral_standard_interval_inside n a b k hk.1 hk.2
      exact (not_lt_of_ge hd) hin
    · have hd := peripheral_standard_interval_outside n a b k (by omega)
      exact (not_lt_of_ge hd) hout
  · rw [peripheralStandardBranch, dif_neg h] at hj
    exact OnePoint.coe_ne_infty z hj.symm

end HodgeLean.Foundations.Program.G34Native
