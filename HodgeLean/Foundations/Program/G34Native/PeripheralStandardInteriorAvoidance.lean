module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardInteriorCoordinates
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardProfileAvoidance
public import HodgeLean.Foundations.Program.G34Native.PeripheralFanBoundary

@[expose] public section

/-! # Standard triangle interiors avoid all edge profile lines -/

set_option maxHeartbeats 400000
noncomputable section
open Convexity
namespace HodgeLean.Foundations.Program.G34Native

/-- An interior point avoids the exterior vertical axis and all finite edge profiles. -/
theorem peripheral_standard_interior_avoids_profiles (n : ℕ)
    (τ : hg2_Tri Unit (n + 2)) (a : StdSimplex ℝ (Fin 3))
    (ha : ∀ j, 0 < a.weights j) :
    ∃ w : ℂ, peripheralStandardTriangle n τ a = (w : OnePoint ℂ) ∧
      (w.re + 11 / 2 ≠ 0 ∨ |w.im| < 10) ∧
      (|w.im| < 10 →
        (∀ j : Fin (n + 1), hg5_rho w ≠ peripheralStandardMark n j) ∧
        ∀ j : Fin (n + 2), hg5_rho w ≠ peripheralStandardWaist n j) := by
  obtain ⟨w, hw, h⟩ := peripheral_standard_interior_coordinates n τ a ha
  refine ⟨w, hw, ?_⟩
  rcases τ with ⟨i, ⟨⟩⟩ | ⟨i, ⟨⟩⟩ <;> dsimp only at h <;> split_ifs at h with hi
  · exact ⟨Or.inr h.2.1, fun _ =>
      peripheral_standard_profile_A_avoid n i hi _ h.2.2.1 h.2.2.2⟩
  · refine ⟨Or.inl h.2.ne', fun hy => ⟨fun j => ?_, fun j => ?_⟩⟩
    · exact peripheral_exterior_profile_ne _ (by positivity) w h.1 hy _
        (peripheral_standard_mark_bound n j).le
    · exact peripheral_exterior_profile_ne _ (by positivity) w h.1 hy _
        (peripheral_standard_waist_bound n j)
  · exact ⟨Or.inr h.2.1, fun _ =>
      peripheral_standard_profile_B_avoid n i hi _ h.2.2.1 h.2.2.2⟩
  · refine ⟨Or.inl h.2.ne, fun hy => ⟨fun j => ?_, fun j => ?_⟩⟩
    · exact peripheral_exterior_profile_ne _ (by positivity) w h.1 hy _
        (peripheral_standard_mark_bound n j).le
    · exact peripheral_exterior_profile_ne _ (by positivity) w h.1 hy _
        (peripheral_standard_waist_bound n j)

#print axioms peripheral_standard_interior_avoids_profiles
end HodgeLean.Foundations.Program.G34Native
