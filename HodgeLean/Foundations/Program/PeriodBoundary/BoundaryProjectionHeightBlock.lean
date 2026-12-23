module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryHeightBlock
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryProjectionUnitHeight

@[expose] public section


/-! # Exponential projection bounds for simultaneous height blocks -/
noncomputable section
open scoped UpperHalfPlane TensorProduct
namespace HodgeLean.Foundations.Program

set_option maxHeartbeats 400000 in
/-- Simultaneously lowering a truncation level by one changes every
actual reference projection by a polynomial times an exponential in that
level, uniformly over all original covering points in the strip.
Source: Schmid, Invent. Math. 22 (1973), §8, exponential strip estimates;
finite-coordinate telescoping. -/
theorem boundary_simultaneous_projection_height_block {n : ℕ} (hn : 0 < n)
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    (hT : ∀ k, IsNilpotent ((boundary_monodromy V z₀ k).toLinearMap - 1))
    (p : ℤ) (a : ℝ) (ha : 0 < a) :
    ∃ D : ℕ, ∃ c K : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ 0 < K ∧
      ∀ (m : ℝ) (hm : 1 ≤ m), a ≤ m → 8 ≤ c * m → ∀ z : Fin n → ℍ,
      (∀ j, |(z j).re| ≤ 1 ∧ a ≤ (z j).im) →
      ‖d1b_proj (boundary_untwisted V z₀ (boundary_heightClamp z (m + 1) (by linarith)) p) -
        d1b_proj (boundary_untwisted V z₀ (boundary_heightClamp z m (by linarith)) p)‖ ≤
      K * (m + 1) ^ D * Real.exp (-(Real.log 2 / 16) * (c * m)) := by
  obtain ⟨D, c, K, hc, hhalf, hK, hb⟩ :=
    boundary_simultaneous_projection_unit_height hn V z₀ hT p a ha
  refine ⟨D, c, n * K, hc, hhalf, mul_pos (by exact_mod_cast hn) hK, ?_⟩
  intro m hm ham hcm z hz
  let f := fun x : Fin n → ℍ ↦ d1b_proj (boundary_untwisted V z₀ x p)
  have h := boundary_heightClamp_block_bound f z a m
    (K * (m + 1) ^ D * Real.exp (-(Real.log 2 / 16) * (c * m)))
    ha ham (fun j ↦ (hz j).2) (by positivity) ?_
  · simpa only [f, dist_eq_norm, mul_assoc] using h
  intro x hx i hmi v hre him
  rw [dist_eq_norm, norm_sub_rev]
  apply hb m hm hcm x (fun j ↦ ⟨?_, (hx j).2⟩) i hmi v hre him
  rw [(hx j).1]
  exact (hz j).1

#print axioms boundary_simultaneous_projection_height_block
end HodgeLean.Foundations.Program
