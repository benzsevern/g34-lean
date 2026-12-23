module

public import HodgeLean.Foundations.Program.G34Native.PeripheralConeGeometry

@[expose] public section

/-! # A numerical invariant for separating finite wedges and outer cones -/

set_option maxHeartbeats 400000
noncomputable section
open Convexity

namespace HodgeLean.Foundations.Program.G34Native

/-- The radial size of a diamond centered on the standard vertical axis. -/
def peripheralFanSize (R : ℝ) (w : ℂ) : ℝ := |w.re + 11 / 2| / R + |w.im| / 10

/-- Cone coordinates determine the radial size exactly, independently of the width. -/
theorem peripheral_cone_fan_size (R k : ℝ) (hR : 0 < R) (hkR : |k| = 2 * R)
    (a : StdSimplex ℝ (Fin 3)) (hS : 0 < a.weights 0 + a.weights 2) (w : ℂ)
    (hre : w.re + 11 / 2 = k * min (a.weights 0) (a.weights 2) /
      (a.weights 0 + a.weights 2) ^ 2)
    (him : w.im = 10 * (a.weights 0 - a.weights 2) / (a.weights 0 + a.weights 2) ^ 2) :
    peripheralFanSize R w = 1 / (a.weights 0 + a.weights 2) := by
  have hm : 0 ≤ min (a.weights 0) (a.weights 2) :=
    le_min (a.weights_nonneg 0) (a.weights_nonneg 2)
  have hS2 : 0 < (a.weights 0 + a.weights 2) ^ 2 := pow_pos hS 2
  have he1 : |k * min (a.weights 0) (a.weights 2)| =
      2 * R * min (a.weights 0) (a.weights 2) := by
    rw [abs_mul, hkR, abs_of_nonneg hm]
  have he2 : |10 * (a.weights 0 - a.weights 2)| = 10 * |a.weights 0 - a.weights 2| := by
    rw [abs_mul]
    norm_num
  rw [peripheralFanSize, hre, him, abs_div, abs_div, abs_of_pos hS2, he1, he2]
  calc
    _ = (2 * min (a.weights 0) (a.weights 2) + |a.weights 0 - a.weights 2|) /
        (a.weights 0 + a.weights 2) ^ 2 := by
      field_simp [hR.ne', hS.ne']
      <;> ring
    _ = (a.weights 0 + a.weights 2) / (a.weights 0 + a.weights 2) ^ 2 := by
      rw [← hg5_split a]
    _ = 1 / (a.weights 0 + a.weights 2) := by
      field_simp

#print axioms peripheralFanSize
#print axioms peripheral_cone_fan_size

end HodgeLean.Foundations.Program.G34Native
