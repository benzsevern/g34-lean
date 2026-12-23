module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryPhasePin
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundarySimultaneousProjectionEnvelope

@[expose] public section


/-! # Exponentially small phase pinning errors for actual projections -/
noncomputable section
open scoped UpperHalfPlane TensorProduct
namespace HodgeLean.Foundations.Program

set_option maxHeartbeats 400000 in
/-- After truncation, the phases of all high coordinates can be pinned
simultaneously with an exponentially decaying reference projection error.
Source: Schmid, Invent. Math. 22 (1973), §8, (8.24)--(8.27);
finite-coordinate polygon inequality. -/
theorem boundary_simultaneous_projection_phase_pin {n : ℕ} (hn : 0 < n)
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    (hT : ∀ k, IsNilpotent ((boundary_monodromy V z₀ k).toLinearMap - 1))
    (p : ℤ) (a : ℝ) (ha : 0 < a) :
    ∃ D : ℕ, ∃ c K : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ 0 < K ∧
      ∀ (t : ℝ) (ht : 1 ≤ t), a ≤ t → 8 ≤ c * t →
      ∀ (z : Fin n → ℍ) (S : Finset (Fin n)),
      (∀ j, |(z j).re| ≤ 1 ∧ a ≤ (z j).im) →
      (∀ j ∈ S, t ≤ (z j).im) → (∀ j ∉ S, (z j).im ≤ t) →
      ‖d1b_proj (boundary_untwisted V z₀ (boundary_heightClamp z t (by linarith)) p) -
        d1b_proj (boundary_untwisted V z₀ (boundary_phasePin z S t (by linarith)) p)‖ ≤
      K * t ^ D * Real.exp (-(Real.log 2 / 16) * (c * t)) := by
  obtain ⟨D, c, K, hc, hhalf, hK, hb⟩ :=
    boundary_simultaneous_projection_height_envelope hn V z₀ hT p a ha
  refine ⟨D, c, n * K, hc, hhalf, mul_pos (by exact_mod_cast hn) hK, ?_⟩
  intro t ht hat hct z S hz hhigh hlow
  let f := fun x : Fin n → ℍ ↦ d1b_proj (boundary_untwisted V z₀ x p)
  have hh := boundary_phasePin_comparison f z S a t
    (K * t ^ D * Real.exp (-(Real.log 2 / 16) * (c * t)))
    ha hat hz hhigh hlow (by positivity) ?_
  · simpa only [f, dist_eq_norm, mul_assoc] using hh
  intro x hx i hi v hv hnorm
  have hxi : 1 ≤ (x i).im := by rw [hi]; exact ht
  have hcx : 8 ≤ c * (x i).im := by rw [hi]; exact hct
  have himdiff : |((v : ℂ) - (x i : ℂ)).im| < c * (x i).im / 4 := by
    change |v.im - (x i).im| < _
    rw [hv, hi, sub_self, abs_zero]
    linarith
  have hp := hb t ht x hx i hxi hcx v himdiff
  rw [hi] at hp
  rw [dist_eq_norm, norm_sub_rev]
  calc
    _ ≤ K * t ^ D * Real.exp (-(Real.log 2 / 16) * (c * t)) *
        ‖(v : ℂ) - (x i : ℂ)‖ := hp
    _ ≤ K * t ^ D * Real.exp (-(Real.log 2 / 16) * (c * t)) * 1 :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = _ := mul_one _

#print axioms boundary_simultaneous_projection_phase_pin
end HodgeLean.Foundations.Program
