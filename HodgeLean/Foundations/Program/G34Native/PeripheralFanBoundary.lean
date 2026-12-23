module

public import HodgeLean.Foundations.Program.G34Native.PeripheralFanSize

@[expose] public section

/-! # The radial bound on a closed finite profile interval -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- A point with profile in the closed finite fan has radial size at most one. -/
theorem peripheral_fan_le_one_of_rho (R : ℝ) (hR : 0 < R) (w : ℂ)
    (hy : |w.im| < 10) (hrho : |hg5_rho w + 11 / 2| ≤ R) :
    peripheralFanSize R w ≤ 1 := by
  have hl : 0 < 1 - |w.im| / 10 := by linarith
  have hρ : hg5_rho w + 11 / 2 = (w.re + 11 / 2) / (1 - |w.im| / 10) := by
    unfold hg5_rho
    ring
  rw [hρ, abs_div, abs_of_pos hl] at hrho
  have hx := (div_le_iff₀ hl).mp hrho
  have hx' : |w.re + 11 / 2| / R ≤ 1 - |w.im| / 10 := by
    apply (div_le_iff₀ hR).mpr
    nlinarith
  unfold peripheralFanSize
  linarith

/-- Exterior points cannot have any profile belonging to the closed finite fan. -/
theorem peripheral_exterior_profile_ne (R : ℝ) (hR : 0 < R) (w : ℂ)
    (hsize : 1 < peripheralFanSize R w) (hy : |w.im| < 10)
    (x : ℝ) (hx : |x + 11 / 2| ≤ R) : hg5_rho w ≠ x := by
  intro heq
  have h := peripheral_fan_le_one_of_rho R hR w hy (heq ▸ hx)
  exact (not_lt_of_ge h) hsize

#print axioms peripheral_fan_le_one_of_rho
#print axioms peripheral_exterior_profile_ne
end HodgeLean.Foundations.Program.G34Native
