module

public import HodgeLean.Foundations.Program.G34Native.PeripheralWedgeInterior

@[expose] public section

/-! # Interior profile bounds with arbitrary wedge endpoints -/

set_option maxHeartbeats 400000
noncomputable section
open Convexity
namespace HodgeLean.Foundations.Program.G34Native

/-- An interior wedge point has profile strictly between its two distinct endpoints. -/
theorem peripheral_wedge_profile (u v : ℝ) (huv : u ≠ v)
    (a : StdSimplex ℝ (Fin 3)) (ha : ∀ j, 0 < a.weights j) :
    |(hg5_wedge u v a).im| < 10 ∧
      min u v < hg5_rho (hg5_wedge u v a) ∧
      hg5_rho (hg5_wedge u v a) < max u v := by
  obtain ⟨hy, θ, h0, h1, hr⟩ := hg5_wedge_int u v a ha
  refine ⟨hy, ?_⟩
  rw [hr]
  rcases lt_or_gt_of_ne huv with h | h
  · rw [min_eq_left h.le, max_eq_right h.le]
    constructor <;> nlinarith
  · rw [min_eq_right h.le, max_eq_left h.le]
    constructor <;> nlinarith

/-- Wedges with endpoints in the finite fan have interiors of radial size less than one. -/
theorem peripheral_wedge_fan_size (R u v : ℝ) (hR : 0 < R) (huv : u ≠ v)
    (hu : |u + 11 / 2| ≤ R) (hv : |v + 11 / 2| ≤ R)
    (a : StdSimplex ℝ (Fin 3)) (ha : ∀ j, 0 < a.weights j) :
    peripheralFanSize R (hg5_wedge u v a) < 1 := by
  obtain ⟨hy, hlo, hhi⟩ := peripheral_wedge_profile u v huv a ha
  apply peripheral_fan_lt_one_of_rho R hR _ hy
  rw [abs_lt]
  have hu' := abs_le.mp hu
  have hv' := abs_le.mp hv
  rcases le_total u v with h | h
  · rw [min_eq_left h] at hlo
    rw [max_eq_right h] at hhi
    constructor <;> linarith
  · rw [min_eq_right h] at hlo
    rw [max_eq_left h] at hhi
    constructor <;> linarith

#print axioms peripheral_wedge_profile
#print axioms peripheral_wedge_fan_size
end HodgeLean.Foundations.Program.G34Native
