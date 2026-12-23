module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryProjectionHeightBlock
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundarySummableTruncation

@[expose] public section


/-! # Uniform summable tails for actual projection truncation -/
noncomputable section
open Filter Topology
open scoped UpperHalfPlane TensorProduct
namespace HodgeLean.Foundations.Program

set_option maxHeartbeats 400000 in
/-- Actual reference projections are uniformly approximated by truncating
all large heights. The error is bounded by a summable tail independent
of the covering point, including arbitrarily unequal coordinate heights.
Source: Schmid, Invent. Math. 22 (1973), §8, summation of exponential
strip estimates; the finite-coordinate polygon inequality. -/
theorem boundary_simultaneous_projection_truncation_tail {n : ℕ} (hn : 0 < n)
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    (hT : ∀ k, IsNilpotent ((boundary_monodromy V z₀ k).toLinearMap - 1))
    (p : ℤ) (a : ℝ) (ha : 0 < a) :
    ∃ d : ℕ → ℝ, Summable d ∧ (∀ k, 0 ≤ d k) ∧ ∃ N : ℕ,
      ∀ z : Fin n → ℍ, (∀ j, |(z j).re| ≤ 1 ∧ a ≤ (z j).im) →
      ∀ m : ℕ, N ≤ m →
      ‖d1b_proj (boundary_untwisted V z₀ z p) -
        d1b_proj (boundary_untwisted V z₀
          (boundary_heightClamp z ((m : ℝ) + 1) (by positivity)) p)‖ ≤
        ∑' k : ℕ, d (k + m) := by
  obtain ⟨D, c, K, hc, hhalf, hK, hb⟩ :=
    boundary_simultaneous_projection_height_block hn V z₀ hT p a ha
  let β := (Real.log 2 / 16) * c
  have hβ : 0 < β := by dsimp [β]; positivity
  let d := fun k : ℕ ↦ K * ((k : ℝ) + 2) ^ D * Real.exp (-β * ((k : ℝ) + 1))
  have hd : Summable d := boundary_polynomial_exponential_blocks_summable D K β hβ
  have hpos : ∀ k, 0 ≤ d k := by intro k; dsimp [d]; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (max a (8 / c))
  refine ⟨d, hd, hpos, N, ?_⟩
  intro z hz m hm
  let u := fun k : ℕ ↦ d1b_proj (boundary_untwisted V z₀
    (boundary_heightClamp z ((k : ℝ) + 1) (by positivity)) p)
  have hu : ∀ᶠ k : ℕ in atTop, u k = d1b_proj (boundary_untwisted V z₀ z p) := by
    filter_upwards [boundary_heightClamp_eventually_eq z] with k hk
    dsimp [u]
    rw [hk]
  have hstep : ∀ k, N ≤ k → dist (u k) (u (k + 1)) ≤ d k := by
    intro k hk
    have hNk : (N : ℝ) ≤ k := by exact_mod_cast hk
    have ham : a ≤ (k : ℝ) + 1 := by linarith [le_max_left a (8 / c)]
    have hcm : 8 ≤ c * ((k : ℝ) + 1) := by
      have hh : 8 / c ≤ (k : ℝ) + 1 := by linarith [le_max_right a (8 / c)]
      have := (div_le_iff₀ hc).mp hh
      nlinarith
    have hh := hb ((k : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) k]) ham hcm z hz
    have hdval : d k = K * (((k : ℝ) + 1) + 1) ^ D *
        Real.exp (-(Real.log 2 / 16) * (c * ((k : ℝ) + 1))) := by
      dsimp [d, β]
      rw [show (k : ℝ) + 2 = ((k : ℝ) + 1) + 1 by ring]
      rw [show -((Real.log 2 / 16) * c) * ((k : ℝ) + 1) =
        -(Real.log 2 / 16) * (c * ((k : ℝ) + 1)) by ring]
    rw [hdval]
    dsimp only [u]
    rw [dist_eq_norm, norm_sub_rev]
    have hclamp : boundary_heightClamp z (((k + 1 : ℕ) : ℝ) + 1) (by positivity) =
        boundary_heightClamp z (((k : ℝ) + 1) + 1) (by positivity) := by
      funext j
      apply UpperHalfPlane.ext
      apply Complex.ext
      · rfl
      · change min (z j).im _ = min (z j).im _
        congr 1
        push_cast
        rfl
    rw [hclamp]
    exact hh
  have hh := boundary_eventually_constant_tail_bound u
    (d1b_proj (boundary_untwisted V z₀ z p)) d hd hpos hu N m hm hstep
  rw [dist_eq_norm, norm_sub_rev] at hh
  exact hh

#print axioms boundary_simultaneous_projection_truncation_tail
end HodgeLean.Foundations.Program
