module

public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryInfinitesimalAction

@[expose] public section

/-! # Actual normalization in a Grassmannian graph chart -/
noncomputable section
namespace HodgeLean.Foundations.Program
variable {E P Q : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [CompleteSpace P]
  [NormedAddCommGroup Q] [NormedSpace ℂ Q]

/-- C1: the graph coordinate of the action on a split plane is obtained by
inverting its head block. Its derivative at the identity is the quotient
of the restriction of the infinitesimal action.
Source: Griffiths, Periods of integrals III, §1, Grassmannian charts. -/
theorem boundary_graph_action_derivative
    (i : P →L[ℂ] E) (p : E →L[ℂ] P) (q : E →L[ℂ] Q)
    (hpi : p.comp i = ContinuousLinearMap.id ℂ P) (hqi : q.comp i = 0)
    (g : ℂ → E →L[ℂ] E) (M : E →L[ℂ] E)
    (hg : HasDerivAt g M 0) (hg0 : g 0 = ContinuousLinearMap.id ℂ E) :
    HasDerivAt (fun t ↦ q.comp ((g t).comp
      (i.comp (Ring.inverse (p.comp ((g t).comp i))))))
      (q.comp (M.comp i)) 0 := by
  let a : ℂ → P →L[ℂ] P := fun t ↦ p.comp ((g t).comp i)
  have ha0 : a 0 = 1 := by
    simp only [a, hg0, ContinuousLinearMap.id_comp, hpi]
    rfl
  have ha : DifferentiableAt ℂ a 0 := by
    exact ((hasDerivAt_const (0 : ℂ) p).clm_comp
      (hg.clm_comp (hasDerivAt_const (0 : ℂ) i))).differentiableAt
  have hau : IsUnit (a 0) := by rw [ha0]; exact isUnit_one
  have hb : DifferentiableAt ℂ (fun t ↦ Ring.inverse (a t)) 0 := by
    simpa only [Function.comp_def] using
      (differentiableAt_inverse (𝕜 := ℂ) hau).comp 0 ha
  apply boundary_normalized_action_derivative i q hqi g M hg hg0
    (fun t ↦ Ring.inverse (a t)) _ hb.hasDerivAt
  simp only [ha0, Ring.inverse_one]
  rfl

#print axioms boundary_graph_action_derivative
end HodgeLean.Foundations.Program
