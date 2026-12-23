module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardInterior
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardOuterInterior

@[expose] public section

/-! # Plane coordinates for every standard triangle interior -/

set_option maxHeartbeats 400000
noncomputable section
open Convexity
namespace HodgeLean.Foundations.Program.G34Native

/-- Every standard triangle interior has finite coordinates with its strict sector bounds. -/
theorem peripheral_standard_interior_coordinates (n : ℕ) (τ : hg2_Tri Unit (n + 2))
    (a : StdSimplex ℝ (Fin 3)) (ha : ∀ j, 0 < a.weights j) :
    ∃ w : ℂ, peripheralStandardTriangle n τ a = (w : OnePoint ℂ) ∧
      match τ with
      | Sum.inl (i, _) => if hi : i.val < n + 1 then
          peripheralFanSize (((n : ℝ) + 1) / 2) w < 1 ∧ |w.im| < 10 ∧
            peripheralStandardWaist n i < hg5_rho w ∧
            hg5_rho w < peripheralStandardMark n ⟨i.val, hi⟩
        else 1 < peripheralFanSize (((n : ℝ) + 1) / 2) w ∧ 0 < w.re + 11 / 2
      | Sum.inr (i, _) => if hi : i.val < n + 1 then
          peripheralFanSize (((n : ℝ) + 1) / 2) w < 1 ∧ |w.im| < 10 ∧
            peripheralStandardMark n ⟨i.val, hi⟩ < hg5_rho w ∧
            hg5_rho w < peripheralStandardWaist n (finRotate (n + 2) i)
        else 1 < peripheralFanSize (((n : ℝ) + 1) / 2) w ∧ w.re + 11 / 2 < 0 := by
  rcases τ with ⟨i, ⟨⟩⟩ | ⟨i, ⟨⟩⟩
  · by_cases hi : i.val < n + 1
    · obtain ⟨w, hw, hy, hlo, hhi, hsize⟩ := peripheral_standard_interior_A n i hi a ha
      exact ⟨w, hw, by simpa only [dif_pos hi] using ⟨hsize, hy, hlo, hhi⟩⟩
    · obtain ⟨w, hw, hsize, hsign⟩ := peripheral_standard_outer_A n i hi a ha
      exact ⟨w, hw, by simpa only [dif_neg hi] using ⟨hsize, hsign⟩⟩
  · by_cases hi : i.val < n + 1
    · obtain ⟨w, hw, hy, hlo, hhi, hsize⟩ := peripheral_standard_interior_B n i hi a ha
      exact ⟨w, hw, by simpa only [dif_pos hi] using ⟨hsize, hy, hlo, hhi⟩⟩
    · obtain ⟨w, hw, hsize, hsign⟩ := peripheral_standard_outer_B n i hi a ha
      exact ⟨w, hw, by simpa only [dif_neg hi] using ⟨hsize, hsign⟩⟩

#print axioms peripheral_standard_interior_coordinates
end HodgeLean.Foundations.Program.G34Native
