module

public import HodgeLean.Foundations.Program.G34Native.PeripheralFanSize

@[expose] public section

/-! # Profile bounds inside a finite fan of arbitrary radius -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Radial size less than one gives a point in the strip with profile between the outer arcs. -/
theorem peripheral_fan_profile_bound (R : ℝ) (hR : 0 < R) (w : ℂ)
    (hN : peripheralFanSize R w < 1) :
    |w.im| < 10 ∧ |hg5_rho w + 11 / 2| < R := by
  have hX : 0 ≤ |w.re + 11 / 2| / R := div_nonneg (abs_nonneg _) hR.le
  have hY : |w.im| < 10 := by unfold peripheralFanSize at hN; linarith
  refine ⟨hY, ?_⟩
  have hl : 0 < 1 - |w.im| / 10 := by linarith
  have hx : |w.re + 11 / 2| / R < 1 - |w.im| / 10 := by
    unfold peripheralFanSize at hN
    linarith
  have hx' := (div_lt_iff₀ hR).mp hx
  have hρ : hg5_rho w + 11 / 2 = (w.re + 11 / 2) / (1 - |w.im| / 10) := by
    unfold hg5_rho
    ring
  rw [hρ, abs_div, abs_of_pos hl]
  apply (div_lt_iff₀ hl).mpr
  nlinarith

#print axioms peripheral_fan_profile_bound
end HodgeLean.Foundations.Program.G34Native
