module

public import HodgeLean.Foundations.Program.G34Native.PeripheralFanSize

@[expose] public section

/-! # A lower radial bound on all non-apex cone points -/

set_option maxHeartbeats 400000
noncomputable section
open Convexity
namespace HodgeLean.Foundations.Program.G34Native

/-- Every non-apex cone point is finite and lies outside or on the finite fan. -/
theorem peripheral_cone_fan_bound (R k : ℝ) (hR : 0 < R) (hk : k ≠ 0)
    (hkR : |k| = 2 * R) (a : StdSimplex ℝ (Fin 3)) (ha : a.weights 1 < 1) :
    ∃ w : ℂ, peripheralStandardCone k hk a = (w : OnePoint ℂ) ∧
      1 ≤ peripheralFanSize R w := by
  have hs := hg5_sum3 a
  have hS : 0 < a.weights 0 + a.weights 2 := by linarith
  have hS1 : a.weights 0 + a.weights 2 ≤ 1 := by
    have h1 := a.weights_nonneg 1
    linarith
  obtain ⟨w, hw, hre, him⟩ := peripheral_cone_coordinates k hk a hS
  refine ⟨w, hw, ?_⟩
  rw [peripheral_cone_fan_size R k hR hkR a hS w hre him]
  exact (one_le_div hS).mpr hS1

#print axioms peripheral_cone_fan_bound
end HodgeLean.Foundations.Program.G34Native
