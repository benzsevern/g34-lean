module

public import HodgeLean.Foundations.Program.G34Native.PeripheralConeGeometry

@[expose] public section

/-! # Coordinate lines containing boundaries of outer cones -/

set_option maxHeartbeats 400000
noncomputable section
open Convexity
namespace HodgeLean.Foundations.Program.G34Native

/-- A cone boundary lies at infinity, on an exterior vertical ray, or on its finite profile. -/
theorem peripheral_cone_boundary_lines (k : ℝ) (hk : k ≠ 0)
    (a : StdSimplex ℝ (Fin 3)) (ha : ∃ j, a.weights j = 0) :
    peripheralStandardCone k hk a = OnePoint.infty ∨
      ∃ w : ℂ, peripheralStandardCone k hk a = (w : OnePoint ℂ) ∧
        ((w.re + 11 / 2 = 0 ∧ 10 ≤ |w.im|) ∨
          (|w.im| < 10 ∧ hg5_rho w = -11 / 2 + k / 2)) := by
  have hs := hg5_sum3 a
  have h0 := a.weights_nonneg 0
  have h1 := a.weights_nonneg 1
  have h2 := a.weights_nonneg 2
  have hSle : a.weights 0 + a.weights 2 ≤ 1 := by linarith
  by_cases hS : a.weights 0 + a.weights 2 = 0
  · left
    change hg5_chartInv (hg5_coneFun k a) = _
    rw [(hg5_coneFun_zero_iff k hk a).mpr hS, hg5_chartInv_zero]
  · have hSpos : 0 < a.weights 0 + a.weights 2 :=
      lt_of_le_of_ne (add_nonneg h0 h2) (Ne.symm hS)
    obtain ⟨w, hw, hre, him⟩ := peripheral_cone_coordinates k hk a hSpos
    right
    refine ⟨w, hw, ?_⟩
    have hsplit := hg5_split a
    have hm : 0 ≤ min (a.weights 0) (a.weights 2) := le_min h0 h2
    by_cases hm0 : min (a.weights 0) (a.weights 2) = 0
    · left
      have hd : |a.weights 0 - a.weights 2| = a.weights 0 + a.weights 2 := by
        rw [hm0] at hsplit
        linarith
      have habs : |w.im| = 10 / (a.weights 0 + a.weights 2) := by
        rw [him, abs_div, abs_mul, abs_of_pos (pow_pos hSpos 2), hd]
        norm_num
        field_simp
      refine ⟨by rw [hre, hm0]; ring, ?_⟩
      rw [habs]
      apply (le_div_iff₀ hSpos).mpr
      linarith
    · have hmpos : 0 < min (a.weights 0) (a.weights 2) := lt_of_le_of_ne hm (Ne.symm hm0)
      have hS1 : a.weights 0 + a.weights 2 = 1 := by
        obtain ⟨j, hj⟩ := ha
        fin_cases j <;> norm_num at hj
        · rw [hj, min_eq_left h2] at hm0
          exact (hm0 rfl).elim
        · linarith
        · rw [hj, min_eq_right h0] at hm0
          exact (hm0 rfl).elim
      rw [hS1, one_pow, div_one] at hre him
      have hdlt : |a.weights 0 - a.weights 2| < 1 := by
        rw [hS1] at hsplit
        linarith
      have habs : |w.im| = 10 * |a.weights 0 - a.weights 2| := by
        rw [him, abs_mul]
        norm_num
      right
      refine ⟨by rw [habs]; linarith, ?_⟩
      have hden : 1 - |a.weights 0 - a.weights 2| =
          2 * min (a.weights 0) (a.weights 2) := by
        rw [hS1] at hsplit
        linarith
      rw [hg5_rho, hre, habs]
      have he : 1 - 10 * |a.weights 0 - a.weights 2| / 10 =
          2 * min (a.weights 0) (a.weights 2) := by linarith [hden]
      rw [he]
      field_simp
      <;> ring

#print axioms peripheral_cone_boundary_lines
end HodgeLean.Foundations.Program.G34Native
