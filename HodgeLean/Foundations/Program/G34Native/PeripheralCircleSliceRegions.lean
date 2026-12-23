module

public import HodgeLean.Foundations.Program.G34Native.PeripheralPathSlices
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-! # The three half-plane portions of a positive circle -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- A cosine height profile puts the first and last quarter paths above the
axis and the intervening half path below it, with their real endpoints retained. -/
theorem peripheral_circle_slice_regions {X : Type} [TopologicalSpace X] {v : X}
    (p : Path v v) (height : X → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hheight : ∀ t, height (p t) = r * Real.cos ((t : ℝ) * (2 * Real.pi))) :
    (∀ t, 0 ≤ height (peripheralPathSlice p 0 ⟨1 / 4, by norm_num⟩ t)) ∧
    (∀ t, height (peripheralPathSlice p ⟨1 / 4, by norm_num⟩ ⟨3 / 4, by norm_num⟩ t) ≤ 0) ∧
    (∀ t, 0 ≤ height (peripheralPathSlice p ⟨3 / 4, by norm_num⟩ 1 t)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    change 0 ≤ height (p (Set.Icc.convexComb 0 ⟨1 / 4, by norm_num⟩ t))
    rw [hheight]
    apply mul_nonneg hr
    apply Real.cos_nonneg_of_mem_Icc
    have h0 := mul_nonneg t.property.1 Real.pi_pos.le
    have h1 := mul_le_mul_of_nonneg_right t.property.2 Real.pi_pos.le
    simp only [Set.Icc.coe_convexComb]
    constructor <;> dsimp <;> nlinarith [Real.pi_pos]
  · intro t
    change height (p (Set.Icc.convexComb ⟨1 / 4, by norm_num⟩ ⟨3 / 4, by norm_num⟩ t)) ≤ 0
    rw [hheight]
    apply mul_nonpos_of_nonneg_of_nonpos hr
    apply Real.cos_nonpos_of_pi_div_two_le_of_le
    all_goals
      have h0 := mul_nonneg t.property.1 Real.pi_pos.le
      have h1 := mul_le_mul_of_nonneg_right t.property.2 Real.pi_pos.le
      simp only [Set.Icc.coe_convexComb]
      nlinarith
  · intro t
    change 0 ≤ height (p (Set.Icc.convexComb ⟨3 / 4, by norm_num⟩ 1 t))
    rw [hheight]
    apply mul_nonneg hr
    rw [← Real.cos_sub_two_pi]
    apply Real.cos_nonneg_of_mem_Icc
    have h0 := mul_nonneg t.property.1 Real.pi_pos.le
    have h1 := mul_le_mul_of_nonneg_right t.property.2 Real.pi_pos.le
    simp only [Set.Icc.coe_convexComb]
    constructor <;> dsimp <;> nlinarith [Real.pi_pos]

end HodgeLean.Foundations.Program.G34Native
