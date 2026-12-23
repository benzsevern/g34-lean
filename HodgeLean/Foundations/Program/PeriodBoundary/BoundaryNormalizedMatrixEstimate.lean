module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryNormalizedLogEstimate
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryOperatorCoordinates

@[expose] public section

/-! # Uniform matrix bounds for normalized actual logarithms -/
noncomputable section
open scoped UpperHalfPlane TensorProduct
namespace HodgeLean.Foundations.Program

/-- After real polarization normalization to the reference flag, each actual
coordinate logarithm has matrix norm bounded by one fixed constant divided
by its coordinate height.
Source: Schmid, Invent. Math. 22 (1973), §8, estimates preceding (8.14). -/
theorem boundary_normalized_coordinate_log_matrix_bound {n : ℕ} (hn : 0 < n)
    (V : d1_PolarizedVHS (Fin n → ℂ) (boundary_punctured n)) (z₀ : Fin n → ℍ)
    (hT : ∀ j, IsNilpotent ((boundary_monodromy V z₀ j).toLinearMap - 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Fin n → ℍ)
      (g : V.L.cFiber (boundary_cover n z₀) ≃ₗ[ℂ] V.L.cFiber (boundary_cover n z₀)),
      e1bor_IsRealIsometry (V.Q (boundary_cover n z₀)) g →
      d1b_act g (boundary_lifted V z₀ z) = boundary_lifted V z₀ z₀ →
      ∀ (i : Fin n), 1 ≤ (z i).im →
      ‖d1b_endCoord (V.L.fiber (boundary_cover n z₀))
        (g.toLinearMap * (e1_monodromyLog (boundary_monodromy V z₀ i).toLinearMap).baseChange ℂ *
          g.symm.toLinearMap)‖ ≤ C / (z i).im := by
  letI c : InnerProductSpace.Core ℂ (V.L.cFiber (boundary_cover n z₀)) :=
    boundary_referenceHodgeCore V z₀ z₀
  letI := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    (F := V.L.cFiber (boundary_cover n z₀))
  letI := InnerProductSpace.ofCore c.toCore
  have hnorm := boundary_referenceHodgeNormSq_eq_core_norm V z₀ z₀
  obtain ⟨B, hB, hb⟩ := boundary_normalized_coordinate_log_hodge_bound hn V z₀ hT
  obtain ⟨K, hK, hk⟩ := boundary_endomorphism_coordinate_bound
    (d1b_endCoord (V.L.fiber (boundary_cover n z₀))).toLinearMap
  refine ⟨K * Real.sqrt B, mul_pos hK (Real.sqrt_pos.2 hB), ?_⟩
  intro z g hg hgz i hy
  let A := g.toLinearMap *
    (e1_monodromyLog (boundary_monodromy V z₀ i).toLinearMap).baseChange ℂ * g.symm.toLinearMap
  have hA : ∀ x, ‖A x‖ ≤ (Real.sqrt B / (z i).im) * ‖x‖ := by
    intro x
    have h := hb z g hg hgz i hy x
    rw [hnorm, hnorm] at h
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity :
      0 ≤ Real.sqrt B / (z i).im * ‖x‖)).mp
    convert! h using 1 <;> simp only [A, Module.End.mul_apply, mul_pow, div_pow, Real.sq_sqrt hB.le]
  have h := hk A (Real.sqrt B / (z i).im) (by positivity) hA
  convert! h using 1 <;> simp only [A, mul_div_assoc]

#print axioms boundary_normalized_coordinate_log_matrix_bound
end HodgeLean.Foundations.Program
