module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryReferenceHodgeCore
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryOperatorCoordinates

@[expose] public section


/-! # Fixed reference matrix bounds for period normalizations -/
noncomputable section
open scoped UpperHalfPlane TensorProduct
namespace HodgeLean.Foundations.Program

/-- Normalizing the actual flag identifies its Hodge norm with the
retained reference Hodge norm.
Source: Schmid, Invent. Math. 22 (1973), §2, (2.10)--(2.11);
Griffiths--Schmid, Acta Math. 123 (1969), §9, real isometry invariance. -/
theorem boundary_normalizing_hodgeNormSq {n : ℕ}
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ z : Fin n → ℍ)
    (g : V.L.cFiber (boundary_cover n z₀) ≃ₗ[ℂ] V.L.cFiber (boundary_cover n z₀))
    (hg : e1bor_IsRealIsometry (V.Q (boundary_cover n z₀)) g)
    (hgz : d1b_act g (boundary_lifted V z₀ z) = boundary_lifted V z₀ z₀)
    (x : V.L.cFiber (boundary_cover n z₀)) :
    boundary_referenceHodgeNormSq V z₀ z₀ (g x) =
      boundary_referenceHodgeNormSq V z₀ z x := by
  rw [boundary_reference_hodgeNormSq_eq_d1b V z₀ z₀, ← hgz,
    d1b_hodgeNormSq_act V.weight (V.Q (boundary_cover n z₀))
      (d1_hodgeNumbers V (boundary_cover n z₀)) hg
      (boundary_lifted_mem_periodDomain V z₀ z),
    boundary_reference_hodgeNormSq_eq_d1b V z₀ z]

#print axioms boundary_normalizing_hodgeNormSq

/-- Both a real period normalization and its inverse have fixed reference
matrix bounds controlled by the product hyperbolic distance. No boundedness
of the untwisted flag in the period domain is used.
Source: Schmid, Invent. Math. 22 (1973), §8, (8.24)--(8.27);
Griffiths--Schmid, Acta Math. 123 (1969), §9, Hodge norm comparison. -/
theorem boundary_normalizing_matrix_growth {n : ℕ} (hn : 0 < n)
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ) :
    ∃ B K : ℝ, 0 < B ∧ 0 < K ∧ ∀ (z : Fin n → ℍ)
      (g : V.L.cFiber (boundary_cover n z₀) ≃ₗ[ℂ] V.L.cFiber (boundary_cover n z₀)),
      e1bor_IsRealIsometry (V.Q (boundary_cover n z₀)) g →
      d1b_act g (boundary_lifted V z₀ z) = boundary_lifted V z₀ z₀ →
      ‖d1b_endCoord (V.L.fiber (boundary_cover n z₀)) g.toLinearMap‖ ≤
          K * Real.sqrt (Real.exp (B * ∑ i, dist (z₀ i) (z i))) ∧
      ‖d1b_endCoord (V.L.fiber (boundary_cover n z₀)) g.symm.toLinearMap‖ ≤
          K * Real.sqrt (Real.exp (B * ∑ i, dist (z₀ i) (z i))) := by
  letI c : InnerProductSpace.Core ℂ (V.L.cFiber (boundary_cover n z₀)) :=
    boundary_referenceHodgeCore V z₀ z₀
  letI := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    (F := V.L.cFiber (boundary_cover n z₀))
  letI := InnerProductSpace.ofCore c.toCore
  have hnorm := boundary_referenceHodgeNormSq_eq_core_norm V z₀ z₀
  obtain ⟨B, hB, hb⟩ := boundary_referenceHodgeNormSq_le_product_dist hn V z₀
  obtain ⟨K, hK, hk⟩ := boundary_endomorphism_coordinate_bound
    (d1b_endCoord (V.L.fiber (boundary_cover n z₀))).toLinearMap
  refine ⟨B, K, hB, hK, ?_⟩
  intro z g hg hgz
  let E := Real.exp (B * ∑ i, dist (z₀ i) (z i))
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hop (A : Module.End ℂ (V.L.cFiber (boundary_cover n z₀)))
      (hA : ∀ x, boundary_referenceHodgeNormSq V z₀ z₀ (A x) ≤
        E * boundary_referenceHodgeNormSq V z₀ z₀ x) :
      ‖d1b_endCoord (V.L.fiber (boundary_cover n z₀)) A‖ ≤ K * Real.sqrt E := by
    apply hk A (Real.sqrt E) (Real.sqrt_nonneg _)
    intro x
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ Real.sqrt E * ‖x‖)).mp
    rw [mul_pow, Real.sq_sqrt hE, ← hnorm, ← hnorm]
    exact hA x
  constructor
  · apply hop g.toLinearMap
    intro x
    rw [LinearEquiv.coe_coe, boundary_normalizing_hodgeNormSq V z₀ z g hg hgz]
    exact hb z₀ z x
  · apply hop g.symm.toLinearMap
    intro x
    have hx := hb z z₀ (g.symm x)
    rw [← boundary_normalizing_hodgeNormSq V z₀ z g hg hgz, g.apply_symm_apply] at hx
    simpa only [LinearEquiv.coe_coe, dist_comm] using hx

#print axioms boundary_normalizing_matrix_growth
end HodgeLean.Foundations.Program
