module

public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryGraphTransitionAnalytic

@[expose] public section

/-! # Local inverse charts for a retained Grassmannian marking -/
noncomputable section
open Filter Topology
namespace HodgeLean.Foundations.Program
variable {P Q : Type*}
  [NormedAddCommGroup P] [NormedSpace ℂ P] [CompleteSpace P]
  [NormedAddCommGroup Q] [NormedSpace ℂ Q]

/-- The actual head block of a marked graph frame is holomorphic.
Source: Griffiths--Harris, Principles of Algebraic Geometry, Ch. 1, §5. -/
theorem boundary_graphHead_analytic
    (g : (P × Q) →L[ℂ] P × Q) (X : P →L[ℂ] Q) :
    AnalyticAt ℂ (boundary_graphHead g) X := by
  have hs := boundary_graphInclusion_analytic X
  have hg := (((ContinuousLinearMap.compL ℂ P (P × Q) (P × Q)) g).analyticAt _).comp hs
  exact (((ContinuousLinearMap.compL ℂ P (P × Q) P)
    (ContinuousLinearMap.fst ℂ P Q)).analyticAt _).comp hg

/-- The inverse marking gives genuine local inverse charts, with both
analyticity assertions and both inverse identities on neighbourhoods.
Source: G34 v1.5, Theorem 6.2 and Proposition 8.5;
Griffiths--Harris, Principles of Algebraic Geometry, Ch. 1, §5. -/
theorem boundary_graph_inverse_charts
    (g : (P × Q) ≃L[ℂ] P × Q) (X : P →L[ℂ] Q)
    (h : IsUnit (boundary_graphHead g.toContinuousLinearMap X)) :
    let χ := boundary_graphTransition g.toContinuousLinearMap
    let θ := boundary_graphTransition g.symm.toContinuousLinearMap
    AnalyticAt ℂ χ X ∧ AnalyticAt ℂ θ (χ X) ∧
      (θ ∘ χ) =ᶠ[𝓝 X] id ∧ (χ ∘ θ) =ᶠ[𝓝 (χ X)] id := by
  dsimp only
  have hi : IsUnit (boundary_graphHead g.symm.toContinuousLinearMap
      (boundary_graphTransition g.toContinuousLinearMap X)) := by
    rw [boundary_inverse_graph_head g X h]
    exact h.ringInverse
  refine ⟨boundary_graphTransition_analytic _ X h,
    boundary_graphTransition_analytic _ _ hi, ?_, ?_⟩
  · filter_upwards [(boundary_graphHead_analytic g.toContinuousLinearMap X).continuousAt.eventually
      (Units.isOpen.mem_nhds h)] with Y hY
    exact boundary_inverse_graph_transition g Y hY
  · filter_upwards [(boundary_graphHead_analytic g.symm.toContinuousLinearMap
      (boundary_graphTransition g.toContinuousLinearMap X)).continuousAt.eventually
      (Units.isOpen.mem_nhds hi)] with Y hY
    exact boundary_inverse_graph_transition g.symm Y hY

#print axioms boundary_graphHead_analytic
#print axioms boundary_graph_inverse_charts
end HodgeLean.Foundations.Program
