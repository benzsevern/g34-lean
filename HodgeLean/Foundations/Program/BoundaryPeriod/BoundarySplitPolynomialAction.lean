module

public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundarySplitFrameAction

@[expose] public section

/-! # The finite square-zero action in retained vector coordinates -/
noncomputable section
namespace HodgeLean.Foundations.Program
variable {E P Q C : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [CompleteSpace P]
  [NormedAddCommGroup Q] [NormedSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup C] [NormedSpace ℂ C]

/-- The centered polynomial action in the actual splitting and coordinates.
Source: G34 v1.5, Proposition 8.5; Schmid (4.12). -/
def boundary_splitCoordinateAction (e : E ≃L[ℂ] P × Q)
    (b : (P →L[ℂ] Q) ≃L[ℂ] C) (X : P →L[ℂ] Q)
    (M : E →L[ℂ] E) (z : ℂ × C) : C :=
  let p := (ContinuousLinearMap.fst ℂ P Q).comp e.toContinuousLinearMap
  let q := (ContinuousLinearMap.snd ℂ P Q).comp e.toContinuousLinearMap
  b (X + boundary_frameGraph p (q - X.comp p)
    ((ContinuousLinearMap.id ℂ E + z.1 • M).comp
      (e.symm.toContinuousLinearMap.comp (boundary_graphInclusion (b.symm z.2)))))

/-- The explicit polynomial action has the actual normalized-frame column.
Source: G34 v1.5, Proposition 8.5; Griffiths--Harris, Ch. 1, §5. -/
theorem boundary_splitCoordinateAction_derivative
    (e : E ≃L[ℂ] P × Q) (b : (P →L[ℂ] Q) ≃L[ℂ] C)
    (s : P →L[ℂ] E) (M : E →L[ℂ] E)
    (h : IsUnit ((ContinuousLinearMap.fst ℂ P Q).comp (e.toContinuousLinearMap.comp s))) :
    let p := (ContinuousLinearMap.fst ℂ P Q).comp e.toContinuousLinearMap
    let q := (ContinuousLinearMap.snd ℂ P Q).comp e.toContinuousLinearMap
    let X := boundary_frameGraph p q s
    HasFDerivAt (boundary_splitCoordinateAction e b X M)
      ((ContinuousLinearMap.fst ℂ ℂ C).smulRight
        (b ((q - X.comp p).comp (M.comp (s.comp (Ring.inverse (p.comp s)))))) +
        ContinuousLinearMap.snd ℂ ℂ C) (0, b X) := by
  apply boundary_split_frame_joint_derivative e b s h
    (fun z ↦ ContinuousLinearMap.id ℂ E + z • M) M
  · convert! (hasDerivAt_const (0 : ℂ) (ContinuousLinearMap.id ℂ E)).add
        ((hasDerivAt_id (0 : ℂ)).smul_const M) using 1 <;> simp
  · exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  · simp only [zero_smul, add_zero]

/-- A nonzero scalar column excludes its sign reversal in the same action.
This mutation check retains both the map and the evaluation point. -/
theorem boundary_scalar_column_rejects_negative {f : ℂ × C → C} {x A : C}
    (hA : A ≠ 0)
    (h : HasFDerivAt f ((ContinuousLinearMap.fst ℂ ℂ C).smulRight A +
      ContinuousLinearMap.snd ℂ ℂ C) (0, x)) :
    ¬ HasFDerivAt f ((ContinuousLinearMap.fst ℂ ℂ C).smulRight (-A) +
      ContinuousLinearMap.snd ℂ ℂ C) (0, x) := by
  intro hn
  have he := congrArg (fun D : ℂ × C →L[ℂ] C ↦ D (1, 0)) (h.unique hn)
  have hz : A = -A := by simpa using he
  apply hA
  have ht : (2 : ℂ) • A = 0 := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
    nth_rw 1 [hz]
    exact neg_add_cancel A
  exact (smul_eq_zero.mp ht).resolve_left (by norm_num)

#print axioms boundary_splitCoordinateAction_derivative
#print axioms boundary_scalar_column_rejects_negative
end HodgeLean.Foundations.Program
