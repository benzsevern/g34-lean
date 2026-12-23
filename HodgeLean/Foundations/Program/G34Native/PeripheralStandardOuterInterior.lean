module

public import HodgeLean.Foundations.Program.G34Native.PeripheralConeInterior

@[expose] public section

/-! # Coordinates of the two standard sectors through infinity -/

set_option maxHeartbeats 400000
noncomputable section
open Convexity
namespace HodgeLean.Foundations.Program.G34Native

/-- The outer A-sector interior lies on the right, outside the finite fan. -/
theorem peripheral_standard_outer_A (n : ℕ) (i : Fin (n + 2))
    (hi : ¬ i.val < n + 1) (a : StdSimplex ℝ (Fin 3)) (ha : ∀ j, 0 < a.weights j) :
    ∃ w : ℂ, peripheralStandardTriangle n (Sum.inl (i, ())) a = (w : OnePoint ℂ) ∧
      1 < peripheralFanSize (((n : ℝ) + 1) / 2) w ∧ 0 < w.re + 11 / 2 := by
  obtain ⟨w, hw, hsize, hsign⟩ := peripheral_cone_interior (((n : ℝ) + 1) / 2)
    ((n : ℝ) + 1) (by positivity) (by positivity)
    (by rw [abs_of_pos (by positivity)]; ring) a ha
  refine ⟨w, ?_, hsize, ?_⟩
  · simpa only [peripheralStandardTriangle, dif_neg hi] using hw
  · exact pos_of_mul_pos_left hsign (by positivity : (0 : ℝ) ≤ n + 1)

/-- The outer B-sector interior lies on the left, outside the finite fan. -/
theorem peripheral_standard_outer_B (n : ℕ) (i : Fin (n + 2))
    (hi : ¬ i.val < n + 1) (a : StdSimplex ℝ (Fin 3)) (ha : ∀ j, 0 < a.weights j) :
    ∃ w : ℂ, peripheralStandardTriangle n (Sum.inr (i, ())) a = (w : OnePoint ℂ) ∧
      1 < peripheralFanSize (((n : ℝ) + 1) / 2) w ∧ w.re + 11 / 2 < 0 := by
  obtain ⟨w, hw, hsize, hsign⟩ := peripheral_cone_interior (((n : ℝ) + 1) / 2)
    (-((n : ℝ) + 1)) (by positivity) (neg_ne_zero.mpr (by positivity))
    (by rw [abs_neg, abs_of_pos (by positivity)]; ring) a ha
  refine ⟨w, ?_, hsize, ?_⟩
  · simpa only [peripheralStandardTriangle, dif_neg hi] using hw
  · have hn : (0 : ℝ) < n + 1 := by positivity
    nlinarith

#print axioms peripheral_standard_outer_A
#print axioms peripheral_standard_outer_B
end HodgeLean.Foundations.Program.G34Native
