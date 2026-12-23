module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardTriangles

@[expose] public section

/-! # Coordinate lines containing boundaries of finite wedges -/

set_option maxHeartbeats 400000
noncomputable section
open Complex Convexity
namespace HodgeLean.Foundations.Program.G34Native

/-- A wedge boundary lies on its endpoint profiles or on the two regular vertices. -/
theorem peripheral_wedge_boundary_lines (u v : ℝ) (a : StdSimplex ℝ (Fin 3))
    (ha : ∃ j, a.weights j = 0) :
    (((hg5_wedge u v a).re + 11 / 2 = 0 ∧ 10 ≤ |(hg5_wedge u v a).im|) ∨
      (|(hg5_wedge u v a).im| < 10 ∧
        (hg5_rho (hg5_wedge u v a) = u ∨ hg5_rho (hg5_wedge u v a) = v))) := by
  have hs := hg5_sum3 a
  have h0 := a.weights_nonneg 0
  have h1 := a.weights_nonneg 1
  have h2 := a.weights_nonneg 2
  have hd : |a.weights 0 - a.weights 2| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have him : (hg5_wedge u v a).im = 10 * (a.weights 0 - a.weights 2) := by
    simp [hg5_wedge_apply]
  have hre : (hg5_wedge u v a).re = -11 / 2 +
      (u + 11 / 2) * (1 - |a.weights 0 - a.weights 2|) + (v - u) * a.weights 1 := by
    simp [hg5_wedge_apply]
  have habs : |(hg5_wedge u v a).im| = 10 * |a.weights 0 - a.weights 2| := by
    rw [him, abs_mul]
    norm_num
  rcases eq_or_lt_of_le hd with heq | hlt
  · have hzero : a.weights 1 = 0 := by
      have hab := (abs_le.mpr ⟨by linarith, by linarith⟩ :
        |a.weights 0 - a.weights 2| ≤ a.weights 0 + a.weights 2)
      linarith
    left
    rw [hre, heq, hzero, habs, heq]
    constructor <;> ring_nf <;> norm_num
  · right
    refine ⟨by rw [habs]; linarith, ?_⟩
    have hl : 1 - |a.weights 0 - a.weights 2| ≠ 0 := by linarith
    have hrho : hg5_rho (hg5_wedge u v a) =
        u + (v - u) * a.weights 1 / (1 - |a.weights 0 - a.weights 2|) := by
      rw [hg5_rho, hre, habs]
      have he : 1 - 10 * |a.weights 0 - a.weights 2| / 10 =
          1 - |a.weights 0 - a.weights 2| := by ring
      rw [he]
      field_simp
      <;> ring
    obtain ⟨j, hj⟩ := ha
    fin_cases j <;> norm_num at hj
    · right
      have he : 1 - |a.weights 0 - a.weights 2| = a.weights 1 := by
        rw [hj, zero_sub, abs_neg, abs_of_nonneg h2]
        linarith
      rw [hrho, ← he]
      field_simp
      <;> ring
    · left
      rw [hrho, hj]
      ring
    · right
      have he : 1 - |a.weights 0 - a.weights 2| = a.weights 1 := by
        rw [hj, sub_zero, abs_of_nonneg h0]
        linarith
      rw [hrho, ← he]
      field_simp
      <;> ring

#print axioms peripheral_wedge_boundary_lines
end HodgeLean.Foundations.Program.G34Native
