module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryPolydiscGeometry

@[expose] public section

noncomputable section
open scoped UpperHalfPlane
namespace HodgeLean.Foundations.Program

/-- A specified lift of every punctured-polydisc point to the actual product
cover, using the principal logarithm coordinatewise.
Source: Schmid, Invent. Math. 22 (1973), §4; the exponential covering. -/
def boundary_principalLift {n : ℕ} (u : boundary_punctured n) : Fin n → ℍ :=
  fun j ↦ ⟨Function.Periodic.invQParam 1 (u.val j), by
    rw [Function.Periodic.im_invQParam]
    exact mul_pos_of_neg_of_neg
      (div_neg_of_neg_of_pos (by norm_num) (by positivity))
      (Real.log_neg (u.property j).1 (u.property j).2)⟩

#print axioms boundary_principalLift

/-- The specified principal lift is a right inverse to the actual product cover.
Source: Schmid, Invent. Math. 22 (1973), §4; inversion of the exponential. -/
theorem boundary_cover_principalLift {n : ℕ} (u : boundary_punctured n) :
    boundary_cover n (boundary_principalLift u) = u := by
  apply Subtype.ext
  funext j
  change Function.Periodic.qParam 1 (Function.Periodic.invQParam 1 (u.val j)) = u.val j
  exact Function.Periodic.qParam_right_inv (by norm_num) (norm_pos_iff.mp (u.property j).1)

#print axioms boundary_cover_principalLift

end HodgeLean.Foundations.Program
