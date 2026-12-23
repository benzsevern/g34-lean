module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardModelApproach

@[expose] public section

/-! # The boundary at the actual outer radius of the twist -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- An ordered block has nonnegative half-width. -/
theorem peripheral_standard_interval_radius_nonneg {n : ℕ} (a b : Fin (n + 1))
    (hab : a ≤ b) : 0 ≤ peripheralStandardIntervalRadius a b := by
  have h : (a.val : ℝ) ≤ b.val := by exact_mod_cast hab
  unfold peripheralStandardIntervalRadius
  linarith

/-- The actual outer radius is positive and lies in the puncture-free gap. -/
theorem peripheral_standard_model_outer_radius {n : ℕ} (a b : Fin (n + 1))
    (hab : a ≤ b) :
    let r := peripheralIntervalOuter (peripheralStandardIntervalRadius a b)
      (peripheralStandardIntervalBaseRadius n a b)
    0 < r ∧ peripheralStandardIntervalRadius a b < r ∧
      r < peripheralStandardIntervalRadius a b + 1 := by
  have hm := peripheral_interval_radii (peripheralStandardIntervalRadius a b)
    (peripheralStandardIntervalBaseRadius n a b)
  have hr := peripheral_standard_interval_radius_nonneg a b hab
  exact ⟨lt_of_le_of_lt hr (hm.1.trans hm.2.1), hm.1.trans hm.2.1, hm.2.2.1⟩

/-- The positive block loop at the exterior base uses exactly the twist's outer radius. -/
def peripheralStandardOuterModelBoundary {n : ℕ} (a b : Fin (n + 1))
    (hab : a ≤ b) : Path (peripheralStandardExteriorBase n) (peripheralStandardExteriorBase n) :=
  peripheralStandardModelBoundary n a b _
    (peripheral_standard_model_outer_radius a b hab).1
    (peripheral_standard_model_outer_radius a b hab).2.1
    (peripheral_standard_model_outer_radius a b hab).2.2

/-- The geometric boundary transported to the original base along the one fixed connector. -/
def peripheralStandardTransportedModelBoundary {n : ℕ} (a b : Fin (n + 1))
    (hab : a ≤ b) : Path (peripheralStandardBase n) (peripheralStandardBase n) :=
  (peripheralStandardExteriorBasePath n).trans
    ((peripheralStandardOuterModelBoundary a b hab).trans
      (peripheralStandardExteriorBasePath n).symm)

end HodgeLean.Foundations.Program.G34Native
