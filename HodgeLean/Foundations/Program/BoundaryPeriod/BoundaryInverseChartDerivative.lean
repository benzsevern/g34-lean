module

public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryDerivativeMatrices

@[expose] public section

/-! # Invertibility from the derivatives of actual inverse charts -/
noncomputable section
open Filter Topology
namespace HodgeLean.Foundations.Program

/-- C5: differentiable inverse charts produce the target linear equivalence
and its invertible matrix. Invertibility of a chosen matrix is not a premise.
Source: G34 v1.5, Theorem 6.2 and Proposition 8.5; the inverse-map chain rule. -/
theorem boundary_inverse_chart_derivative {m : ℕ}
    (χ θ : (Fin m → ℂ) → Fin m → ℂ) (x : Fin m → ℂ)
    (hχ : DifferentiableAt ℂ χ x) (hθ : DifferentiableAt ℂ θ (χ x))
    (hleft : (θ ∘ χ) =ᶠ[𝓝 x] id)
    (hright : (χ ∘ θ) =ᶠ[𝓝 (χ x)] id) :
    ∃ e : (Fin m → ℂ) ≃ₗ[ℂ] (Fin m → ℂ),
      e.toLinearMap = (fderiv ℂ χ x).toLinearMap ∧
      e.symm.toLinearMap = (fderiv ℂ θ (χ x)).toLinearMap ∧
      IsUnit (LinearMap.toMatrix' e.toLinearMap) := by
  have hv : θ (χ x) = x := hleft.eq_of_nhds
  have hL := (hθ.hasFDerivAt.comp x hχ.hasFDerivAt).congr_of_eventuallyEq hleft.symm
  have hR := ((show DifferentiableAt ℂ χ (θ (χ x)) by
    simpa only [hv] using hχ).hasFDerivAt.comp (χ x) hθ.hasFDerivAt).congr_of_eventuallyEq hright.symm
  have hLi := hL.unique (hasFDerivAt_id x)
  have hRi := hR.unique (hasFDerivAt_id (χ x))
  let D := (fderiv ℂ χ x).toLinearMap
  let B := (fderiv ℂ θ (χ x)).toLinearMap
  have hBD : B.comp D = LinearMap.id := congrArg ContinuousLinearMap.toLinearMap hLi
  have hDB : D.comp B = LinearMap.id := by
    have h := congrArg ContinuousLinearMap.toLinearMap hRi
    rw [hv] at h
    exact h
  let e : (Fin m → ℂ) ≃ₗ[ℂ] (Fin m → ℂ) :=
    { D with
      invFun := B
      left_inv := fun v ↦ congrArg (fun f : (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ) ↦ f v) hBD
      right_inv := fun v ↦ congrArg (fun f : (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ) ↦ f v) hDB }
  exact ⟨e, rfl, rfl, boundary_target_chart_unit e⟩

#print axioms boundary_inverse_chart_derivative
end HodgeLean.Foundations.Program
