module

public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryFrameGraph
public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryGraphAction

@[expose] public section

/-! # Infinitesimal logarithm action on the extracted marked frame -/
noncomputable section
namespace HodgeLean.Foundations.Program
variable {E P Q : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [CompleteSpace P]
  [NormedAddCommGroup Q] [NormedSpace ℂ Q]

/-- The quotient projection centered at the plane of an actual frame
annihilates its normalized inclusion. This uses the extracted graph
coordinate, rather than a specified limiting tangent.
Source: G34 v1.5, Proposition 8.5; Grassmannian graph charts. -/
theorem boundary_frameGraph_quotient (p : E →L[ℂ] P) (q : E →L[ℂ] Q)
    (s : P →L[ℂ] E) (hu : IsUnit (p.comp s)) :
    (q - (boundary_frameGraph p q s).comp p).comp
      (s.comp (Ring.inverse (p.comp s))) = 0 := by
  have hp : p.comp (s.comp (Ring.inverse (p.comp s))) = 1 := by
    rw [← ContinuousLinearMap.comp_assoc]
    exact Ring.mul_inverse_cancel (p.comp s) hu
  rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_assoc, hp]
  change boundary_frameGraph p q s - boundary_frameGraph p q s = 0
  exact sub_self _

/-- Differentiating the action on an extracted marked frame gives the
restriction of the actual generator followed by the quotient projection.
The head inverse is constructed, including when the initial graph is nonzero.
Source: G34 v1.5, Proposition 8.5; Griffiths, Periods of integrals III, §1. -/
theorem boundary_frameGraph_action_derivative
    (p : E →L[ℂ] P) (q : E →L[ℂ] Q) (s : P →L[ℂ] E)
    (hu : IsUnit (p.comp s))
    (g : ℂ → E →L[ℂ] E) (M : E →L[ℂ] E)
    (hg : HasDerivAt g M 0) (hg0 : g 0 = ContinuousLinearMap.id ℂ E) :
    let i := s.comp (Ring.inverse (p.comp s))
    let q₀ := q - (boundary_frameGraph p q s).comp p
    HasDerivAt (fun t ↦ q₀.comp ((g t).comp
      (i.comp (Ring.inverse (p.comp ((g t).comp i))))))
      (q₀.comp (M.comp i)) 0 := by
  dsimp only
  apply boundary_graph_action_derivative
  · rw [← ContinuousLinearMap.comp_assoc]
    exact Ring.mul_inverse_cancel (p.comp s) hu
  · exact boundary_frameGraph_quotient p q s hu
  · exact hg
  · exact hg0

#print axioms boundary_frameGraph_quotient
#print axioms boundary_frameGraph_action_derivative
end HodgeLean.Foundations.Program
