module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundarySimultaneousProjectionDecay
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundarySimultaneousMarkingGrowth

@[expose] public section


/-! # Exponential projection variation with polynomial height control -/
noncomputable section
open scoped UpperHalfPlane TensorProduct
namespace HodgeLean.Foundations.Program

set_option maxHeartbeats 400000 in
/-- The actual simultaneous untwist obeys a uniform reference-projection
variation estimate with a polynomial height envelope and exponential decay
in the varying coordinate. All marking factors have been eliminated.
Source: Schmid, Invent. Math. 22 (1973), §8, (8.24)--(8.27). -/
theorem boundary_simultaneous_projection_height_envelope {n : ℕ} (hn : 0 < n)
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    (hT : ∀ k, IsNilpotent ((boundary_monodromy V z₀ k).toLinearMap - 1))
    (p : ℤ) (a : ℝ) (ha : 0 < a) :
    ∃ D : ℕ, ∃ c K : ℝ, 0 < c ∧ c ≤ 1 / 2 ∧ 0 < K ∧
      ∀ R : ℝ, 1 ≤ R → ∀ z : Fin n → ℍ,
      (∀ j, |(z j).re| ≤ 1 ∧ a ≤ (z j).im ∧ (z j).im ≤ R) →
      ∀ i : Fin n, 1 ≤ (z i).im → 8 ≤ c * (z i).im → ∀ v : ℍ,
      |((v : ℂ) - (z i : ℂ)).im| < c * (z i).im / 4 →
      ‖d1b_proj (boundary_untwisted V z₀ (Function.update z i v) p) -
        d1b_proj (boundary_untwisted V z₀ z p)‖ ≤
      K * R ^ D * Real.exp (-(Real.log 2 / 16) * (c * (z i).im)) * ‖(v : ℂ) - (z i : ℂ)‖ := by
  obtain ⟨c, K, hc, hhalf, hK, hb⟩ := boundary_simultaneous_projection_coordinate_decay hn V z₀ hT p
  obtain ⟨D, C, hC, hmark⟩ := boundary_simultaneous_marking_height_bound hn V z₀ a ha
  refine ⟨D + D, c, K * C ^ 2, hc, hhalf, by positivity, ?_⟩
  intro R hR z hz
  obtain ⟨g, hg⟩ := hb z
  have hm := hmark R hR z g hz hg.1 hg.2.1
  let F : ℝ := ‖PeriodDomainGeometryGeo_theta (V.L.fiber (boundary_cover n z₀))
    (boundary_simultaneousForward V z₀ z g)‖
  let G : ℝ := ‖PeriodDomainGeometryGeo_theta (V.L.fiber (boundary_cover n z₀))
    (boundary_simultaneousBackward V z₀ z g)‖
  have hprod : F * G ≤ C ^ 2 * R ^ (D + D) := by
    calc
      _ ≤ (C * R ^ D) * (C * R ^ D) :=
        mul_le_mul hm.1 hm.2 (norm_nonneg _) (by positivity)
      _ = _ := by rw [pow_add]; ring
  intro i hy hheight v hv
  have hp := hg.2.2 i hy hheight v hv
  calc
    _ ≤ K * F * G * Real.exp (-(Real.log 2 / 16) * (c * (z i).im)) * ‖(v : ℂ) - (z i : ℂ)‖ := hp
    _ = K * (F * G) * Real.exp (-(Real.log 2 / 16) * (c * (z i).im)) * ‖(v : ℂ) - (z i : ℂ)‖ := by ring
    _ ≤ K * (C ^ 2 * R ^ (D + D)) *
        Real.exp (-(Real.log 2 / 16) * (c * (z i).im)) * ‖(v : ℂ) - (z i : ℂ)‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hprod hK.le) (Real.exp_pos _).le) (norm_nonneg _)
    _ = _ := by ring

#print axioms boundary_simultaneous_projection_height_envelope
end HodgeLean.Foundations.Program
