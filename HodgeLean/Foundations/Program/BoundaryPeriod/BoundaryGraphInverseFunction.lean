module

public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryMarkedChartDerivative
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

@[expose] public section

/-! # Inverse function charts for the actual marked graph transition -/
noncomputable section
open Filter Topology
namespace HodgeLean.Foundations.Program
variable {P Q : Type*}
  [NormedAddCommGroup P] [NormedSpace ℂ P] [CompleteSpace P]
  [NormedAddCommGroup Q] [NormedSpace ℂ Q] [CompleteSpace Q]

/-- The holomorphic inverse function theorem applied to the retained graph
transition. The forward map is the literal graph transition, and the
inverse derivative belongs to that same map.
Source: Griffiths--Harris, Principles of Algebraic Geometry, Ch. 1, §5. -/
theorem boundary_graph_inverse_function_chart
    (g : (P × Q) ≃L[ℂ] P × Q) (X : P →L[ℂ] Q)
    (h : IsUnit (boundary_graphHead g.toContinuousLinearMap X)) :
    ∃ e : (P →L[ℂ] Q) ≃L[ℂ] (P →L[ℂ] Q),
    ∃ φ : OpenPartialHomeomorph (P →L[ℂ] Q) (P →L[ℂ] Q),
      (φ : (P →L[ℂ] Q) → (P →L[ℂ] Q)) =
        boundary_graphTransition g.toContinuousLinearMap ∧
      X ∈ φ.source ∧
      HasStrictFDerivAt (φ : (P →L[ℂ] Q) → (P →L[ℂ] Q)) e.toContinuousLinearMap X ∧
      HasStrictFDerivAt (φ.symm : (P →L[ℂ] Q) → (P →L[ℂ] Q))
        e.symm.toContinuousLinearMap (φ X) ∧
      (φ.symm : (P →L[ℂ] Q) → (P →L[ℂ] Q)) =ᶠ[𝓝 (φ X)]
        boundary_graphTransition g.symm.toContinuousLinearMap := by
  obtain ⟨e, he, _⟩ := boundary_marked_chart_derivative g X h
  have hs := (boundary_graphTransition_analytic g.toContinuousLinearMap X h).hasStrictFDerivAt
  rw [he.fderiv] at hs
  let φ := hs.toOpenPartialHomeomorph (boundary_graphTransition g.toContinuousLinearMap)
  refine ⟨e, φ, rfl, hs.mem_toOpenPartialHomeomorph_source, hs,
    hs.to_localInverse, ?_⟩
  apply Filter.EventuallyEq.symm
  apply hs.localInverse_unique
  filter_upwards [boundary_graph_head_eventually g.toContinuousLinearMap X h] with Y hY
  exact boundary_inverse_graph_transition g Y hY

#print axioms boundary_graph_inverse_function_chart
end HodgeLean.Foundations.Program
