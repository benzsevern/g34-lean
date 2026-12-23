module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryNormalizerPolynomialGrowth
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryReferenceExponentialGrowth

@[expose] public section


/-! # Operator norm growth for actual normalizations -/
noncomputable section
open scoped UpperHalfPlane TensorProduct
namespace HodgeLean.Foundations.Program

set_option maxHeartbeats 400000 in
/-- Both Euclidean reference operators of an actual normalization obey a
uniform product-of-height-powers bound above any positive height floor.
Source: Schmid, Invent. Math. 22 (1973), §8, (8.24)--(8.27). -/
theorem boundary_normalizing_operator_polynomial_growth {n : ℕ} (hn : 0 < n)
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    (a : ℝ) (ha : 0 < a) :
    ∃ B K : ℝ, 0 < B ∧ 0 < K ∧ ∀ (z : Fin n → ℍ)
      (g : V.L.cFiber (boundary_cover n z₀) ≃ₗ[ℂ] V.L.cFiber (boundary_cover n z₀)),
      (∀ i, |(z i).re| ≤ 1 ∧ a ≤ (z i).im) →
      e1bor_IsRealIsometry (V.Q (boundary_cover n z₀)) g →
      d1b_act g (boundary_lifted V z₀ z) = boundary_lifted V z₀ z₀ →
      ‖PeriodDomainGeometryGeo_theta (V.L.fiber (boundary_cover n z₀)) g.toLinearMap‖ ≤
          K * ∏ i, (1 + (z i).im) ^ B ∧
      ‖PeriodDomainGeometryGeo_theta (V.L.fiber (boundary_cover n z₀)) g.symm.toLinearMap‖ ≤
          K * ∏ i, (1 + (z i).im) ^ B := by
  obtain ⟨B, K, hB, hK, hb⟩ := boundary_normalizing_matrix_polynomial_growth_above hn V z₀ a ha
  obtain ⟨C, hC, hc⟩ := boundary_reference_operator_matrix_bound (H := V.L.fiber (boundary_cover n z₀))
  refine ⟨B, C * K, hB, mul_pos hC hK, ?_⟩
  intro z g hz hg hgz
  have hh := hb z g hz hg hgz
  constructor
  · exact (hc g.toLinearMap).trans (by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh.1 hC.le)
  · exact (hc g.symm.toLinearMap).trans (by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh.2 hC.le)

#print axioms boundary_normalizing_operator_polynomial_growth
end HodgeLean.Foundations.Program
