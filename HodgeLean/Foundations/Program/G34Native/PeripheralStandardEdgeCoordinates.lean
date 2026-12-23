module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardEdgeFormulas

@[expose] public section

/-! # Coordinates of open standard edges -/

set_option maxHeartbeats 400000
noncomputable section
open Complex Convexity
namespace HodgeLean.Foundations.Program.G34Native

/-- Each open edge has finite coordinates, its oriented height, and its named profile. -/
theorem peripheral_standard_edge_coordinates (n : ℕ) (ε : hg2_Edge Unit (n + 2))
    (s : unitInterval) (hs : s ∈ Set.Ioo 0 1) :
    ∃ w : ℂ, (peripheralStandardDelta n).edge ε s = (w : OnePoint ℂ) ∧
      match ε with
      | Sum.inl (i, _) => if hi : i.val < n + 1 then
          w.im = 10 * (1 - (s : ℝ)) ∧ hg5_rho w = peripheralStandardMark n ⟨i.val, hi⟩
        else w.re + 11 / 2 = 0 ∧ w.im = 10 / (1 - (s : ℝ))
      | Sum.inr (Sum.inl (i, _)) =>
          w.im = 10 * (1 - 2 * (s : ℝ)) ∧ hg5_rho w = peripheralStandardWaist n i
      | Sum.inr (Sum.inr (i, _)) => if hi : i.val < n + 1 then
          w.im = -10 * (s : ℝ) ∧ hg5_rho w = peripheralStandardMark n ⟨i.val, hi⟩
        else w.re + 11 / 2 = 0 ∧ w.im = -10 / (s : ℝ) := by
  have hs0 : 0 < (s : ℝ) := hs.1
  have hs1 : (s : ℝ) < 1 := hs.2
  rcases ε with ⟨i, ⟨⟩⟩ | ⟨i, ⟨⟩⟩ | ⟨i, ⟨⟩⟩
  · by_cases hi : i.val < n + 1
    · refine ⟨_, peripheral_standard_edge_E n i hi s, ?_⟩
      simp only [dif_pos hi, hg5_rho, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im,
        mul_zero, mul_one, zero_add, add_re, mul_re, sub_zero, add_zero]
      refine ⟨trivial, ?_⟩
      rw [abs_of_pos (by nlinarith)]
      have he : 1 - 10 * (1 - (s : ℝ)) / 10 = s := by ring
      rw [he]
      field_simp
      <;> ring
    · refine ⟨_, (peripheral_standard_edge_E_outer n i hi s).trans
        (hg5_edgeE_12_lt s hs1.ne), ?_⟩
      simp only [dif_neg hi, add_re, add_im, mul_re, mul_im, I_re, I_im,
        ofReal_re, ofReal_im, mr_centre]
      norm_num
  · refine ⟨_, peripheral_standard_edge_F n i s, ?_⟩
    simp only [hg5_rho, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im,
      mul_zero, mul_one, zero_add, add_re, mul_re, sub_zero, add_zero]
    refine ⟨trivial, ?_⟩
    have hab : |1 - 2 * (s : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> linarith
    rw [abs_mul, show |(10 : ℝ)| = 10 by norm_num]
    have he : 1 - 10 * |1 - 2 * (s : ℝ)| / 10 = 1 - |1 - 2 * (s : ℝ)| := by ring
    rw [he]
    have hl : 1 - |1 - 2 * (s : ℝ)| ≠ 0 := by linarith
    field_simp
    <;> ring
  · by_cases hi : i.val < n + 1
    · refine ⟨_, peripheral_standard_edge_H n i hi s, ?_⟩
      simp only [dif_pos hi, hg5_rho, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im,
        mul_zero, mul_one, zero_add, add_re, mul_re, sub_zero, add_zero]
      refine ⟨trivial, ?_⟩
      rw [abs_of_neg (by nlinarith)]
      have he : 1 - -(-10 * (s : ℝ)) / 10 = 1 - s := by ring
      rw [he]
      have hl : 1 - (s : ℝ) ≠ 0 := by linarith
      field_simp
      <;> ring
    · refine ⟨_, (peripheral_standard_edge_H_outer n i hi s).trans
        (hg5_edgeH_12_pos s hs0.ne'), ?_⟩
      simp only [dif_neg hi, sub_re, sub_im, mul_re, mul_im, I_re, I_im,
        ofReal_re, ofReal_im, mr_centre]
      norm_num
      <;> simp [neg_div]

#print axioms peripheral_standard_edge_coordinates
end HodgeLean.Foundations.Program.G34Native
