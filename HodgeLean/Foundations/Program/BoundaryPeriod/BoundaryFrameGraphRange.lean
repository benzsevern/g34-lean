module

public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryFrameGraph

@[expose] public section

/-! # Graph normalization depends on the literal plane -/
noncomputable section
namespace HodgeLean.Foundations.Program
variable {E P Q : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup P] [NormedSpace ℂ P]
  [NormedAddCommGroup Q] [NormedSpace ℂ Q]

/-- Two frames of the same plane have identical graph coordinates in any
fixed splitting where their heads are invertible. This compares their
actual ranges, rather than only their dimensions.
Source: Griffiths--Harris, Principles of Algebraic Geometry, Ch. 1, §5. -/
theorem boundary_frameGraph_eq_of_range (p : E →L[ℂ] P) (q : E →L[ℂ] Q)
    (s t : P →L[ℂ] E) (h : LinearMap.range s.toLinearMap = LinearMap.range t.toLinearMap)
    (hs : IsUnit (p.comp s)) (ht : IsUnit (p.comp t)) :
    boundary_frameGraph p q s = boundary_frameGraph p q t := by
  apply ContinuousLinearMap.ext
  intro v
  have hm : s (Ring.inverse (p.comp s) v) ∈ LinearMap.range t.toLinearMap := by
    rw [← h]
    exact ⟨Ring.inverse (p.comp s) v, rfl⟩
  obtain ⟨w, hw⟩ := hm
  simp only [ContinuousLinearMap.coe_coe] at hw
  have hp : (p.comp t) w = v := by
    change p (t w) = v
    rw [hw]
    exact congrArg (fun D : P →L[ℂ] P ↦ D v) (Ring.mul_inverse_cancel (p.comp s) hs)
  have hi : Ring.inverse (p.comp t) ((p.comp t) w) = w :=
    congrArg (fun D : P →L[ℂ] P ↦ D w) (Ring.inverse_mul_cancel (p.comp t) ht)
  have hwv : w = Ring.inverse (p.comp t) v := by
    rw [hp] at hi
    exact hi.symm
  change q (s (Ring.inverse (p.comp s) v)) = q (t (Ring.inverse (p.comp t) v))
  rw [← hw, hwv]

#print axioms boundary_frameGraph_eq_of_range
end HodgeLean.Foundations.Program
