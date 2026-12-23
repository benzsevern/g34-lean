module

public import HodgeLean.Foundations.Program.G34Native.PeripheralFanSize

@[expose] public section

/-! # Interior separation inequalities for outer cones -/

set_option maxHeartbeats 400000
noncomputable section
open Convexity

namespace HodgeLean.Foundations.Program.G34Native

/-- A cone interior lies strictly outside the finite fan and strictly on its signed side. -/
theorem peripheral_cone_interior (R k : ℝ) (hR : 0 < R) (hk : k ≠ 0)
    (hkR : |k| = 2 * R) (a : StdSimplex ℝ (Fin 3)) (ha : ∀ j, 0 < a.weights j) :
    ∃ w : ℂ, peripheralStandardCone k hk a = (w : OnePoint ℂ) ∧
      1 < peripheralFanSize R w ∧ 0 < (w.re + 11 / 2) * k := by
  have hS : 0 < a.weights 0 + a.weights 2 := add_pos (ha 0) (ha 2)
  have hS1 : a.weights 0 + a.weights 2 < 1 := by
    have hs := hg5_sum3 a
    have h1 := ha 1
    linarith
  obtain ⟨w, hw, hre, him⟩ := peripheral_cone_coordinates k hk a hS
  refine ⟨w, hw, ?_, ?_⟩
  · rw [peripheral_cone_fan_size R k hR hkR a hS w hre him]
    exact (one_lt_div hS).mpr hS1
  · have hm : 0 < min (a.weights 0) (a.weights 2) := lt_min (ha 0) (ha 2)
    have hp : 0 < k ^ 2 * min (a.weights 0) (a.weights 2) :=
      mul_pos (sq_pos_of_ne_zero hk) hm
    rw [hre, div_mul_eq_mul_div]
    convert div_pos hp (pow_pos hS 2) using 1 <;> ring

#print axioms peripheral_cone_interior

end HodgeLean.Foundations.Program.G34Native
