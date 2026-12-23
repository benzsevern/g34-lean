module

public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryGraphTransitionAnalytic

@[expose] public section

/-! # Inverse derivatives of the actual marked graph transition -/
noncomputable section
open Filter Topology
namespace HodgeLean.Foundations.Program
variable {P Q : Type*}
  [NormedAddCommGroup P] [NormedSpace ℂ P] [CompleteSpace P]
  [NormedAddCommGroup Q] [NormedSpace ℂ Q] [CompleteSpace Q]

/-- The invertible-head graph locus is a neighbourhood of each of its points.
Source: Griffiths--Harris, ch. 1, §5; openness of invertibility. -/
theorem boundary_graph_head_eventually (g : (P × Q) →L[ℂ] P × Q) (X : P →L[ℂ] Q)
    (h : IsUnit (boundary_graphHead g X)) :
    ∀ᶠ Y in 𝓝 X, IsUnit (boundary_graphHead g Y) := by
  have hf := boundary_graphInclusion_analytic X
  have hg := (((ContinuousLinearMap.compL ℂ P (P × Q) (P × Q)) g).analyticAt _).comp hf
  have hp := (((ContinuousLinearMap.compL ℂ P (P × Q) P)
    (ContinuousLinearMap.fst ℂ P Q)).analyticAt _).comp hg
  exact hp.continuousAt.eventually (Units.isOpen.mem_nhds h)

/-- C5: the derivative of the graph chart transition induced by a marking
is an actual continuous linear equivalence. Both its inverse chart and its
inverse derivative are constructed; no invertibility assertion is an input.
Source: G34 v1.5, Theorem 6.2 and Proposition 8.5; inverse graph charts. -/
theorem boundary_marked_chart_derivative (g : (P × Q) ≃L[ℂ] P × Q)
    (X : P →L[ℂ] Q) (h : IsUnit (boundary_graphHead g.toContinuousLinearMap X)) :
    ∃ e : (P →L[ℂ] Q) ≃L[ℂ] (P →L[ℂ] Q),
      HasFDerivAt (boundary_graphTransition g.toContinuousLinearMap)
        e.toContinuousLinearMap X ∧
      HasFDerivAt (boundary_graphTransition g.symm.toContinuousLinearMap)
        e.symm.toContinuousLinearMap (boundary_graphTransition g.toContinuousLinearMap X) := by
  let χ := boundary_graphTransition g.toContinuousLinearMap
  let θ := boundary_graphTransition g.symm.toContinuousLinearMap
  have hu : IsUnit (boundary_graphHead g.symm.toContinuousLinearMap (χ X)) := by
    rw [boundary_inverse_graph_head g X h]
    exact h.ringInverse
  have hχ := (boundary_graphTransition_analytic g.toContinuousLinearMap X h).differentiableAt
  have hθ := (boundary_graphTransition_analytic g.symm.toContinuousLinearMap (χ X) hu).differentiableAt
  have hleft : (θ ∘ χ) =ᶠ[𝓝 X] id :=
    (boundary_graph_head_eventually g.toContinuousLinearMap X h).mono fun Y hY ↦
      boundary_inverse_graph_transition g Y hY
  have hright : (χ ∘ θ) =ᶠ[𝓝 (χ X)] id :=
    (boundary_graph_head_eventually g.symm.toContinuousLinearMap (χ X) hu).mono fun Y hY ↦
      boundary_inverse_graph_transition g.symm Y hY
  have hv : θ (χ X) = X := hleft.eq_of_nhds
  have hL := (hθ.hasFDerivAt.comp X hχ.hasFDerivAt).congr_of_eventuallyEq hleft.symm
  have hR := ((show DifferentiableAt ℂ χ (θ (χ X)) by
    simpa only [hv] using hχ).hasFDerivAt.comp (χ X) hθ.hasFDerivAt).congr_of_eventuallyEq hright.symm
  let D := fderiv ℂ χ X
  let B := fderiv ℂ θ (χ X)
  have hBD : B.comp D = ContinuousLinearMap.id ℂ _ := hL.unique (hasFDerivAt_id X)
  have hDB : D.comp B = ContinuousLinearMap.id ℂ _ := by
    have hh := hR.unique (hasFDerivAt_id (χ X))
    rw [hv] at hh
    exact hh
  let e : (P →L[ℂ] Q) ≃L[ℂ] (P →L[ℂ] Q) :=
    { D with
      invFun := B
      left_inv := fun v ↦ congrArg (fun f : (P →L[ℂ] Q) →L[ℂ] (P →L[ℂ] Q) ↦ f v) hBD
      right_inv := fun v ↦ congrArg (fun f : (P →L[ℂ] Q) →L[ℂ] (P →L[ℂ] Q) ↦ f v) hDB
      continuous_invFun := B.continuous }
  exact ⟨e, hχ.hasFDerivAt, hθ.hasFDerivAt⟩

#print axioms boundary_graph_head_eventually
#print axioms boundary_marked_chart_derivative
end HodgeLean.Foundations.Program
