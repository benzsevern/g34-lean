module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryNormalizerGrowth
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryFundamentalStripDistance

@[expose] public section


/-! # Polynomial height bounds for actual normalizations -/
noncomputable section
open scoped UpperHalfPlane TensorProduct
namespace HodgeLean.Foundations.Program

/-- On a covering fundamental strip, both normalization matrices grow at
most by a fixed product of powers of coordinate heights. The exponent and
constant are independent of the point and of the chosen real normalizer.
Source: Schmid, Invent. Math. 22 (1973), §8, (8.24)--(8.27);
Beardon, The Geometry of Discrete Groups, §7.2. -/
theorem boundary_normalizing_matrix_polynomial_growth {n : ℕ} (hn : 0 < n)
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ) :
    ∃ B K : ℝ, 0 < B ∧ 0 < K ∧ ∀ (z : Fin n → ℍ)
      (g : V.L.cFiber (boundary_cover n z₀) ≃ₗ[ℂ] V.L.cFiber (boundary_cover n z₀)),
      (∀ i, |(z i).re| ≤ 1 ∧ 1 ≤ (z i).im) →
      e1bor_IsRealIsometry (V.Q (boundary_cover n z₀)) g →
      d1b_act g (boundary_lifted V z₀ z) = boundary_lifted V z₀ z₀ →
      ‖d1b_endCoord (V.L.fiber (boundary_cover n z₀)) g.toLinearMap‖ ≤
          K * ∏ i, (z i).im ^ B ∧
      ‖d1b_endCoord (V.L.fiber (boundary_cover n z₀)) g.symm.toLinearMap‖ ≤
          K * ∏ i, (z i).im ^ B := by
  classical
  obtain ⟨B, K, hB, hK, hgrowth⟩ := boundary_normalizing_matrix_growth hn V z₀
  choose C hC hdist using fun i ↦ boundary_fundamental_strip_distance (z₀ i)
  refine ⟨B, K * Real.exp (B * ∑ i, C i), hB, mul_pos hK (Real.exp_pos _), ?_⟩
  intro z g hz hg hgz
  have hd : ∑ i, dist (z₀ i) (z i) ≤ (∑ i, C i) + ∑ i, Real.log (z i).im := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ hdist i (z i) (hz i).1 (hz i).2
  have hx : 0 ≤ B * ∑ i, dist (z₀ i) (z i) :=
    mul_nonneg hB.le (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
  have hExp1 : 1 ≤ Real.exp (B * ∑ i, dist (z₀ i) (z i)) := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hx
  have hprod : Real.exp (B * ∑ i, Real.log (z i).im) = ∏ i, (z i).im ^ B := by
    rw [Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    rw [Real.rpow_def_of_pos (z i).im_pos]
    congr 1
    ring
  have hs : Real.sqrt (Real.exp (B * ∑ i, dist (z₀ i) (z i))) ≤
      Real.exp (B * ∑ i, C i) * ∏ i, (z i).im ^ B := by
    calc
      _ ≤ Real.exp (B * ∑ i, dist (z₀ i) (z i)) :=
        Real.sqrt_le_self_iff.mpr (Or.inr hExp1)
      _ ≤ Real.exp (B * ((∑ i, C i) + ∑ i, Real.log (z i).im)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd hB.le)
      _ = _ := by rw [mul_add, Real.exp_add, hprod]
  obtain ⟨h₁, h₂⟩ := hgrowth z g hg hgz
  constructor
  · exact h₁.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hs hK.le)
  · exact h₂.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hs hK.le)

#print axioms boundary_normalizing_matrix_polynomial_growth

/-- Above any positive height floor in a covering fundamental strip, both normalization matrices grow at
most by a fixed product of powers of coordinate heights. The exponent and
constant are independent of the point and of the chosen real normalizer.
Source: Schmid, Invent. Math. 22 (1973), §8, (8.24)--(8.27);
Beardon, The Geometry of Discrete Groups, §7.2. -/
theorem boundary_normalizing_matrix_polynomial_growth_above {n : ℕ} (hn : 0 < n)
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ) (a : ℝ) (ha : 0 < a) :
    ∃ B K : ℝ, 0 < B ∧ 0 < K ∧ ∀ (z : Fin n → ℍ)
      (g : V.L.cFiber (boundary_cover n z₀) ≃ₗ[ℂ] V.L.cFiber (boundary_cover n z₀)),
      (∀ i, |(z i).re| ≤ 1 ∧ a ≤ (z i).im) →
      e1bor_IsRealIsometry (V.Q (boundary_cover n z₀)) g →
      d1b_act g (boundary_lifted V z₀ z) = boundary_lifted V z₀ z₀ →
      ‖d1b_endCoord (V.L.fiber (boundary_cover n z₀)) g.toLinearMap‖ ≤
          K * ∏ i, (1 + (z i).im) ^ B ∧
      ‖d1b_endCoord (V.L.fiber (boundary_cover n z₀)) g.symm.toLinearMap‖ ≤
          K * ∏ i, (1 + (z i).im) ^ B := by
  classical
  obtain ⟨B, K, hB, hK, hgrowth⟩ := boundary_normalizing_matrix_growth hn V z₀
  choose C hC hdist using fun i ↦ boundary_fundamental_strip_distance_above (z₀ i) a ha
  refine ⟨B, K * Real.exp (B * ∑ i, C i), hB, mul_pos hK (Real.exp_pos _), ?_⟩
  intro z g hz hg hgz
  have hd : ∑ i, dist (z₀ i) (z i) ≤ (∑ i, C i) + ∑ i, Real.log (1 + (z i).im) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ hdist i (z i) (hz i).1 (hz i).2
  have hx : 0 ≤ B * ∑ i, dist (z₀ i) (z i) :=
    mul_nonneg hB.le (Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
  have hExp1 : 1 ≤ Real.exp (B * ∑ i, dist (z₀ i) (z i)) := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hx
  have hprod : Real.exp (B * ∑ i, Real.log (1 + (z i).im)) = ∏ i, (1 + (z i).im) ^ B := by
    rw [Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro i _
    rw [Real.rpow_def_of_pos (by positivity : 0 < 1 + (z i).im)]
    congr 1
    ring
  have hs : Real.sqrt (Real.exp (B * ∑ i, dist (z₀ i) (z i))) ≤
      Real.exp (B * ∑ i, C i) * ∏ i, (1 + (z i).im) ^ B := by
    calc
      _ ≤ Real.exp (B * ∑ i, dist (z₀ i) (z i)) :=
        Real.sqrt_le_self_iff.mpr (Or.inr hExp1)
      _ ≤ Real.exp (B * ((∑ i, C i) + ∑ i, Real.log (1 + (z i).im))) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd hB.le)
      _ = _ := by rw [mul_add, Real.exp_add, hprod]
  obtain ⟨h₁, h₂⟩ := hgrowth z g hg hgz
  constructor
  · exact h₁.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hs hK.le)
  · exact h₂.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hs hK.le)


#print axioms boundary_normalizing_matrix_polynomial_growth_above
end HodgeLean.Foundations.Program
