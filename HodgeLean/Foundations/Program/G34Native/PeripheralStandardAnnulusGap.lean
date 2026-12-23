module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardIntervalAnnulus

@[expose] public section

/-! # Strict exclusion of all standard marks from the crossing band -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Every finite standard mark is strictly separated from the entire selected
annular band in the actual endpoint-centered coordinate. -/
theorem peripheral_standard_annulus_strict_gap (n : ℕ) (a b : Fin (n + 1))
    (j : Fin (n + 1)) :
    ‖(peripheralStandardMark n j : ℂ) - peripheralStandardIntervalCenter n a b‖ <
      peripheralIntervalInner (peripheralStandardIntervalRadius a b)
        (peripheralStandardIntervalBaseRadius n a b) ∨
    peripheralIntervalOuter (peripheralStandardIntervalRadius a b)
        (peripheralStandardIntervalBaseRadius n a b) <
      ‖(peripheralStandardMark n j : ℂ) - peripheralStandardIntervalCenter n a b‖ := by
  have hr := peripheral_interval_radii (peripheralStandardIntervalRadius a b)
    (peripheralStandardIntervalBaseRadius n a b)
  by_cases hj : a ≤ j ∧ j ≤ b
  · left
    exact (peripheral_standard_interval_inside n a b j hj.1 hj.2).trans_lt hr.1
  · right
    exact hr.2.2.1.trans_le (peripheral_standard_interval_outside n a b j (by omega))

/-- The literal set of centered finite standard marks satisfies the strict
avoidance hypothesis of the annular crossing square. -/
theorem peripheral_standard_annulus_mark_set (n : ℕ) (a b : Fin (n + 1)) :
    ∀ z ∈ Set.range (fun j : Fin (n + 1) =>
      (peripheralStandardMark n j : ℂ) - peripheralStandardIntervalCenter n a b),
      ‖z‖ < peripheralIntervalInner (peripheralStandardIntervalRadius a b)
          (peripheralStandardIntervalBaseRadius n a b) ∨
      peripheralIntervalOuter (peripheralStandardIntervalRadius a b)
          (peripheralStandardIntervalBaseRadius n a b) < ‖z‖ := by
  rintro _ ⟨j, rfl⟩
  exact peripheral_standard_annulus_strict_gap n a b j

end HodgeLean.Foundations.Program.G34Native
