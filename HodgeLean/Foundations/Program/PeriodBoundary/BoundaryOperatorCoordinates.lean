module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

/-! # Operator estimates in fixed finite dimensional coordinates -/
noncomputable section
namespace HodgeLean.Foundations.Program

/-- A fixed linear coordinate map on endomorphisms turns a uniform operator
bound into a uniform coordinate bound, with one constant independent of the
endomorphism.
Source: Bourbaki, Topological Vector Spaces, ch. I, §2, finite dimensional
continuity; Schmid, Invent. Math. 22 (1973), §8, (8.14). -/
theorem boundary_endomorphism_coordinate_bound
    {W M : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    [NormedAddCommGroup M] [NormedSpace ℂ M]
    (coord : Module.End ℂ W →ₗ[ℂ] M) :
    ∃ K : ℝ, 0 < K ∧ ∀ (A : Module.End ℂ W) (c : ℝ), 0 ≤ c →
      (∀ x : W, ‖A x‖ ≤ c * ‖x‖) → ‖coord A‖ ≤ K * c := by
  let L : (W →L[ℂ] W) →L[ℂ] M :=
    (coord.comp (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := W) (F' := W)).symm.toLinearMap).toContinuousLinearMap
  refine ⟨‖L‖ + 1, by positivity, ?_⟩
  intro A c hc hA
  have hAc : ‖(LinearMap.toContinuousLinearMap (A : W →ₗ[ℂ] W))‖ ≤ c :=
    ContinuousLinearMap.opNorm_le_bound _ hc hA
  calc
    ‖coord A‖ = ‖L (LinearMap.toContinuousLinearMap (A : W →ₗ[ℂ] W))‖ := rfl
    _ ≤ ‖L‖ * ‖(LinearMap.toContinuousLinearMap (A : W →ₗ[ℂ] W))‖ := L.le_opNorm _
    _ ≤ ‖L‖ * c := mul_le_mul_of_nonneg_left hAc (norm_nonneg _)
    _ ≤ (‖L‖ + 1) * c := mul_le_mul_of_nonneg_right (by linarith) hc

#print axioms boundary_endomorphism_coordinate_bound
end HodgeLean.Foundations.Program
