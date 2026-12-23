module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMeridianRadialGapProofs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Radial separation from affine collision avoidance

Implication from avoidance of collisions on the punctured multiplier disk to a
strict radial gap about the rotation centre. This is a local motion calculation.
-/

public section

namespace HodgeLean.Foundations.Program.G34Native

/-- A stationary point off the centre and avoided by the full punctured
multiplier disk lies strictly outside the moving point's orbit circle.
Source: G34 v1.5, Lemma 8.2, affine plumbing coordinates and the punctured polydisc. -/
theorem powered_meridian_support_gap (c x y : ℂ) (hy : y ≠ c)
    (havoid : ∀ u : ℂ, u ≠ 0 → ‖u‖ ≤ 1 → c + u * (x - c) ≠ y) :
    ‖x - c‖ < ‖y - c‖ :=
  powered_meridian_support_gap_aux c x y hy havoid

-- The orbit disk about 2 fills radii up to 3. The stationary mark at -3
-- is at radius 5 on the opposite side of the centre.
example :
    (∀ u : ℂ, u ≠ 0 → ‖u‖ ≤ 1 → 2 + u * ((5 : ℂ) - 2) ≠ -3) ∧
    ‖(5 : ℂ) - 2‖ = 3 ∧ ‖(-3 : ℂ) - 2‖ = 5 := by
  have hleft : (5 : ℂ) - 2 = ((3 : ℝ) : ℂ) := by norm_num
  have hright : (-3 : ℂ) - 2 = ((-5 : ℝ) : ℂ) := by norm_num
  have hnormLeft : ‖(5 : ℂ) - 2‖ = 3 := by
    rw [hleft, Complex.norm_real]
    norm_num
  have hnormRight : ‖(-3 : ℂ) - 2‖ = 5 := by
    rw [hright, Complex.norm_real]
    norm_num
  refine ⟨?_, hnormLeft, hnormRight⟩
  intro u _ hu he
  have hmul : u * ((5 : ℂ) - 2) = (-3 : ℂ) - 2 := by
    rw [eq_sub_iff_add_eq, add_comm, he]
  have h := congrArg (fun z : ℂ ↦ ‖z‖) hmul
  rw [norm_mul, hnormLeft, hnormRight] at h
  linarith

end HodgeLean.Foundations.Program.G34Native
