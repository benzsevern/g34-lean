module

public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryInverseChartDerivative

@[expose] public section

/-! # Graph chart transitions under a fixed marking -/
noncomputable section
namespace HodgeLean.Foundations.Program
variable {P Q : Type*}
  [NormedAddCommGroup P] [NormedSpace ℂ P]
  [NormedAddCommGroup Q] [NormedSpace ℂ Q]

/-- The inclusion of the graph of `X`.
Source: Griffiths--Harris, ch. 1, §5, Grassmannian graph charts. -/
def boundary_graphInclusion (X : P →L[ℂ] Q) : P →L[ℂ] P × Q :=
  (ContinuousLinearMap.id ℂ P).prod X

/-- The head block of a marked graph frame.
Source: G34 v1.5, Theorem 6.2; Grassmannian graph charts. -/
def boundary_graphHead (g : (P × Q) →L[ℂ] P × Q) (X : P →L[ℂ] Q) : P →L[ℂ] P :=
  (ContinuousLinearMap.fst ℂ P Q).comp (g.comp (boundary_graphInclusion X))

/-- The tail block of a marked graph frame.
Source: G34 v1.5, Theorem 6.2; Grassmannian graph charts. -/
def boundary_graphTail (g : (P × Q) →L[ℂ] P × Q) (X : P →L[ℂ] Q) : P →L[ℂ] Q :=
  (ContinuousLinearMap.snd ℂ P Q).comp (g.comp (boundary_graphInclusion X))

/-- The graph transition induced by a marking, on its invertible-head locus.
Source: G34 v1.5, Theorem 6.2 and Proposition 8.5. -/
def boundary_graphTransition (g : (P × Q) →L[ℂ] P × Q) (X : P →L[ℂ] Q) : P →L[ℂ] Q :=
  (boundary_graphTail g X).comp (Ring.inverse (boundary_graphHead g X))

/-- Normalizing the marked frame produces the actual graph inclusion.
Source: Griffiths--Harris, ch. 1, §5. -/
theorem boundary_marked_graph_frame (g : (P × Q) →L[ℂ] P × Q) (X : P →L[ℂ] Q)
    (h : IsUnit (boundary_graphHead g X)) :
    (g.comp (boundary_graphInclusion X)).comp (Ring.inverse (boundary_graphHead g X)) =
      boundary_graphInclusion (boundary_graphTransition g X) := by
  have hi := Ring.mul_inverse_cancel (boundary_graphHead g X) h
  apply ContinuousLinearMap.ext
  intro v
  apply Prod.ext
  · exact congrArg (fun f : P →L[ℂ] P ↦ f v) hi
  · rfl

/-- The inverse marking has inverse head block at the transformed graph.
This supplies invertibility of that second head without a new premise.
Source: Griffiths--Harris, ch. 1, §5; inverse graph chart transitions. -/
theorem boundary_inverse_graph_head (g : (P × Q) ≃L[ℂ] P × Q) (X : P →L[ℂ] Q)
    (h : IsUnit (boundary_graphHead g.toContinuousLinearMap X)) :
    boundary_graphHead g.symm.toContinuousLinearMap
      (boundary_graphTransition g.toContinuousLinearMap X) =
        Ring.inverse (boundary_graphHead g.toContinuousLinearMap X) := by
  apply ContinuousLinearMap.ext
  intro v
  have hf := congrArg (fun f : P →L[ℂ] P × Q ↦ f v)
    (boundary_marked_graph_frame g.toContinuousLinearMap X h)
  have hh := congrArg (fun w : P × Q ↦ (g.symm w).1) hf
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply, boundary_graphHead,
    boundary_graphInclusion, ContinuousLinearMap.coe_fst', ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply] using hh.symm

/-- Changing a graph chart by a marking and then its inverse recovers the
same graph coordinate, retaining the chosen marking throughout.
Source: G34 v1.5, Theorem 6.2 and Proposition 8.5. -/
theorem boundary_inverse_graph_transition (g : (P × Q) ≃L[ℂ] P × Q) (X : P →L[ℂ] Q)
    (h : IsUnit (boundary_graphHead g.toContinuousLinearMap X)) :
    boundary_graphTransition g.symm.toContinuousLinearMap
      (boundary_graphTransition g.toContinuousLinearMap X) = X := by
  rw [boundary_graphTransition, boundary_inverse_graph_head g X h, Ring.inverse_inverse h]
  apply ContinuousLinearMap.ext
  intro v
  have hf := congrArg (fun f : P →L[ℂ] P × Q ↦ f (boundary_graphHead g.toContinuousLinearMap X v))
    (boundary_marked_graph_frame g.toContinuousLinearMap X h)
  have hi := congrArg (fun f : P →L[ℂ] P ↦ f v)
    (Ring.inverse_mul_cancel (boundary_graphHead g.toContinuousLinearMap X) h)
  change Ring.inverse (boundary_graphHead g.toContinuousLinearMap X)
    (boundary_graphHead g.toContinuousLinearMap X v) = v at hi
  have hh := congrArg (fun w : P × Q ↦ (g.symm w).2) hf
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hi,
    ContinuousLinearEquiv.symm_apply_apply, boundary_graphTail, boundary_graphInclusion,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.prod_apply] using hh.symm

#print axioms boundary_marked_graph_frame
#print axioms boundary_inverse_graph_head
#print axioms boundary_inverse_graph_transition
end HodgeLean.Foundations.Program
