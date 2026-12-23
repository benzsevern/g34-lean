module

public import HodgeLean.Foundations.Program.G34Native.PeripheralFanSize

@[expose] public section

/-! # Numerical interior bounds for finite wedges -/

set_option maxHeartbeats 400000
noncomputable section
open Convexity

namespace HodgeLean.Foundations.Program.G34Native

/-- A point between the outer profiles lies strictly inside the finite fan. -/
theorem peripheral_fan_lt_one_of_rho (R : ℝ) (hR : 0 < R) (w : ℂ)
    (hy : |w.im| < 10) (hrho : |hg5_rho w + 11 / 2| < R) :
    peripheralFanSize R w < 1 := by
  have hl : 0 < 1 - |w.im| / 10 := by linarith
  have hρ : hg5_rho w + 11 / 2 = (w.re + 11 / 2) / (1 - |w.im| / 10) := by
    unfold hg5_rho
    ring
  rw [hρ, abs_div, abs_of_pos hl] at hrho
  have hx : |w.re + 11 / 2| < R * (1 - |w.im| / 10) := (div_lt_iff₀ hl).mp hrho
  have hx' : |w.re + 11 / 2| / R < 1 - |w.im| / 10 := by
    apply (div_lt_iff₀ hR).mpr
    nlinarith
  unfold peripheralFanSize
  linarith

#print axioms peripheral_fan_lt_one_of_rho

end HodgeLean.Foundations.Program.G34Native
