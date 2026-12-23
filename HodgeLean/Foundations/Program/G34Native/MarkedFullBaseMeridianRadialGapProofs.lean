module
-- shake: keep-all

public import Mathlib.Analysis.Complex.Basic

public section

namespace HodgeLean.Foundations.Program.G34Native

theorem powered_meridian_support_gap_aux (c x y : ℂ) (hy : y ≠ c)
    (havoid : ∀ u : ℂ, u ≠ 0 → ‖u‖ ≤ 1 → c + u * (x - c) ≠ y) :
    ‖x - c‖ < ‖y - c‖ := by
  by_contra hlt
  have hle := le_of_not_gt hlt
  have hyc : y - c ≠ 0 := sub_ne_zero.mpr hy
  have hxc : x - c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hle
    exact (norm_pos_iff.mpr hyc).not_ge hle
  have hnorm : ‖(y - c) / (x - c)‖ ≤ 1 := by
    rw [norm_div]
    exact (div_le_one₀ (norm_pos_iff.mpr hxc)).2 hle
  apply havoid ((y - c) / (x - c)) (div_ne_zero hyc hxc) hnorm
  rw [div_mul_cancel₀ _ hxc, add_comm c, sub_add_cancel]

end HodgeLean.Foundations.Program.G34Native
