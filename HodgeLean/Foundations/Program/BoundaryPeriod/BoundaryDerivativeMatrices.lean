module

public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryDerivativeDecay
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

/-! # Source scaling and matrix transport for logarithmic derivatives -/
noncomputable section
open Filter Topology
open scoped Matrix
namespace HodgeLean.Foundations.Program

/-- C5, source coordinates: logarithmic scaling is invertible at every
interior point. No uniform bound on its inverse is required.
Source: G34 v1.5, Proposition 8.5, `∂/∂zⱼ = 2πi uⱼ ∂/∂uⱼ`. -/
theorem boundary_source_scaling_unit {n : ℕ} (u : Fin n → ℂ)
    (hu : ∀ j, u j ≠ 0) :
    IsUnit (Matrix.diagonal (fun j ↦ 2 * Real.pi * Complex.I * u j)) := by
  apply Matrix.isUnit_diagonal.mpr
  exact Pi.isUnit_iff.mpr fun j ↦ isUnit_iff_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) (hu j))

/-- C5, target coordinates: the matrix of a linear chart equivalence is
invertible, with the inverse chart giving its matrix inverse.
Source: G34 v1.5, Theorem 6.2 and Proposition 8.5, inverse chart derivatives. -/
theorem boundary_target_chart_unit {m : ℕ}
    (e : (Fin m → ℂ) ≃ₗ[ℂ] (Fin m → ℂ)) :
    IsUnit (LinearMap.toMatrix' e.toLinearMap) := by
  refine ⟨⟨LinearMap.toMatrix' e.toLinearMap,
    LinearMap.toMatrix' e.symm.toLinearMap, ?_, ?_⟩, rfl⟩
  · rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_symm, LinearMap.toMatrix'_id]
  · rw [← LinearMap.toMatrix'_comp, LinearEquiv.symm_comp, LinearMap.toMatrix'_id]

/-- Source scaling and target translation act on every derivative column in precisely the convention
of the boundary record. Source: G34 v1.5, Proposition 8.5; Mathlib `LinearMap.toMatrix'`. -/
theorem boundary_scaled_derivative_column {n m : ℕ}
    (D : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ))
    (L : Matrix (Fin m) (Fin m) ℂ) (a : Fin n → ℂ) (i : Fin m) (j : Fin n) :
    (L * LinearMap.toMatrix' D * Matrix.diagonal a) i j =
      (L *ᵥ D (a j • Pi.single j 1)) i := by
  rw [Matrix.mul_diagonal, map_smul, Matrix.mulVec_smul]
  have h : (L * LinearMap.toMatrix' D) i j = (L *ᵥ D (Pi.single j 1)) i := rfl
  rw [h]
  change _ * a j = a j * _
  ring

/-- C4 in a fixed matrix chart: simultaneous convergence of all columns
from the extended chart and the vanishing logarithmic derivative errors.
The derivative equation is pointwise at interior points, rather than an
assumption about its limit or rank.
Source: G34 v1.5, Proposition 8.5. -/
theorem boundary_scaled_matrix_tendsto {n m : ℕ}
    (ψ : (Fin n → ℂ) → Fin m → ℂ) (hψ : AnalyticAt ℂ ψ 0)
    (A : Fin n → (Fin n → ℂ) → Fin m → ℂ)
    (hA : ∀ j, ContinuousAt (A j) 0)
    (period : (Fin n → ℂ) → Fin m → ℂ)
    (L : (Fin n → ℂ) → Matrix (Fin m) (Fin m) ℂ)
    {X : Type*} {l : Filter X} {u : X → Fin n → ℂ}
    (hu : Tendsto u l (𝓝 0))
    (heq : ∀ x j, L (u x) *ᵥ
        fderiv ℂ period (u x) ((2 * Real.pi * Complex.I * u x j) • Pi.single j 1) =
      A j (u x) + (2 * Real.pi * Complex.I * u x j) •
        fderiv ℂ ψ (u x) (Pi.single j 1)) :
    Tendsto (fun x ↦ L (u x) * LinearMap.toMatrix'
      (fderiv ℂ period (u x)).toLinearMap *
      Matrix.diagonal (fun j ↦ 2 * Real.pi * Complex.I * u x j)) l
      (𝓝 (fun i j ↦ A j 0 i)) := by
  have hc := boundary_derivative_columns_tendsto hψ A hA hu
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have hj := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hc j) i)
  apply hj.congr'
  exact Eventually.of_forall fun x ↦ by
    dsimp only
    rw [boundary_scaled_derivative_column]
    exact congrFun (heq x j).symm i

#print axioms boundary_source_scaling_unit
#print axioms boundary_target_chart_unit
#print axioms boundary_scaled_derivative_column
#print axioms boundary_scaled_matrix_tendsto
end HodgeLean.Foundations.Program
