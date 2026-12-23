module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardProfileOrder
public import HodgeLean.Foundations.Program.G34Native.PeripheralWedgeBounds

@[expose] public section

/-! # Strict profile coordinates of finite standard triangle interiors -/

set_option maxHeartbeats 400000
noncomputable section
open Convexity
namespace HodgeLean.Foundations.Program.G34Native

/-- A finite A-triangle interior lies in its own open half-sector of the finite fan. -/
theorem peripheral_standard_interior_A (n : ℕ) (i : Fin (n + 2))
    (hi : i.val < n + 1) (a : StdSimplex ℝ (Fin 3)) (ha : ∀ j, 0 < a.weights j) :
    ∃ w : ℂ, peripheralStandardTriangle n (Sum.inl (i, ())) a = (w : OnePoint ℂ) ∧
      |w.im| < 10 ∧ peripheralStandardWaist n i < hg5_rho w ∧
      hg5_rho w < peripheralStandardMark n ⟨i.val, hi⟩ ∧
      peripheralFanSize (((n : ℝ) + 1) / 2) w < 1 := by
  have hlt := (peripheral_standard_profile_order n i hi).1
  obtain ⟨hy, hlo, hhi⟩ := peripheral_wedge_profile _ _ hlt.ne a ha
  rw [min_eq_left hlt.le] at hlo
  rw [max_eq_right hlt.le] at hhi
  refine ⟨hg5_wedge _ _ a, ?_, hy, hlo, hhi, ?_⟩
  · simp only [peripheralStandardTriangle, dif_pos hi, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk]
  · exact peripheral_wedge_fan_size _ _ _ (by positivity) hlt.ne
      (peripheral_standard_waist_bound n i)
      (peripheral_standard_mark_bound n ⟨i.val, hi⟩).le a ha

/-- A finite B-triangle interior lies in the other open half-sector of its finite fan. -/
theorem peripheral_standard_interior_B (n : ℕ) (i : Fin (n + 2))
    (hi : i.val < n + 1) (a : StdSimplex ℝ (Fin 3)) (ha : ∀ j, 0 < a.weights j) :
    ∃ w : ℂ, peripheralStandardTriangle n (Sum.inr (i, ())) a = (w : OnePoint ℂ) ∧
      |w.im| < 10 ∧ peripheralStandardMark n ⟨i.val, hi⟩ < hg5_rho w ∧
      hg5_rho w < peripheralStandardWaist n (finRotate (n + 2) i) ∧
      peripheralFanSize (((n : ℝ) + 1) / 2) w < 1 := by
  have hlt := (peripheral_standard_profile_order n i hi).2
  obtain ⟨hy, hlo, hhi⟩ := peripheral_wedge_profile _ _ hlt.ne' a ha
  rw [min_eq_right hlt.le] at hlo
  rw [max_eq_left hlt.le] at hhi
  refine ⟨hg5_wedge _ _ a, ?_, hy, hlo, hhi, ?_⟩
  · simp only [peripheralStandardTriangle, dif_pos hi, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk]
  · exact peripheral_wedge_fan_size _ _ _ (by positivity) hlt.ne'
      (peripheral_standard_waist_bound n (finRotate (n + 2) i))
      (peripheral_standard_mark_bound n ⟨i.val, hi⟩).le a ha

#print axioms peripheral_standard_interior_A
#print axioms peripheral_standard_interior_B
end HodgeLean.Foundations.Program.G34Native
