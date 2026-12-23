module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingAtlas
public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingBasePresentation
public import HodgeLean.Foundations.Program.G34Native.MarkedSmoothingAtlasDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedInteriorSmoothingDefs
public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryPolydiscGeometry

/-! The powered Appendix A chart and its literal marked-cover selector. -/

@[expose] public section

noncomputable section

open scoped UpperHalfPlane
open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native

/-- The return powers of the ordered tuple, with indices starting at zero.
Source: G34 v1.5, Appendix A, p. 28, column `k_j`. -/
def markedRootPlumbingHurwitzPeriod (j : Fin 17) : ℕ :=
  if j = 2 ∨ j = 4 ∨ j = 11 then 2 else 1

example : markedRootPlumbingHurwitzPeriod 11 = 2 := by decide

/-- The orders of the semisimple parts of the marked return actions.
Source: G34 v1.5, Appendix A, p. 28, column `m_j`. -/
def markedRootPlumbingSemisimplePeriod (_ : Fin 17) : ℕ := 1

example (j : Fin 17) : markedRootPlumbingSemisimplePeriod j = 1 := rfl

/-- The order of the centre of the printed reflection group.
Source: G34 v1.5, Appendix A, p. 27, The tuple. -/
def markedRootPlumbingCenterOrder : ℕ := 6

example : 0 < markedRootPlumbingCenterOrder := by decide

/-- The coordinate powers in the marked base change.
Source: G34 v1.5, Lemma 8.2 and Appendix A, pp. 27–28. -/
def markedRootPlumbingExponent (j : Fin 17) : ℕ :=
  markedRootPlumbingCenterOrder * markedRootPlumbingHurwitzPeriod j *
    markedRootPlumbingSemisimplePeriod j

/-- Every coordinate of the printed base-change exponent is positive.
Source: G34 v1.5, §8.1, Lemma 8.3 and Appendix A, pp. 27–28. -/
public theorem markedRootPlumbingExponent_pos : ∀ j, 0 < markedRootPlumbingExponent j := by
  intro j
  fin_cases j <;> decide +kernel

example : 0 < markedRootPlumbingExponent 2 :=
  markedRootPlumbingExponent_pos 2

#print axioms markedRootPlumbingExponent_pos

example : markedRootPlumbingExponent 2 = 12 ∧ markedRootPlumbingExponent 0 = 6 := by
  decide

/-- Pull back the marked plumbing polydisc along the coordinatewise power map.
Source: G34 v1.5, Lemma 8.2; `smoothing_power_neighborhood`. -/
abbrev markedRootPlumbingChart (e : Fin 17 → ℕ) :=
  smoothing_power_neighborhood marked_plumbing_neighborhood e

example (e : Fin 17 → ℕ) (t : Fin 17 → ℂ) :
    t ∈ markedRootPlumbingChart e ↔ (fun j ↦ t j ^ e j) ∈ marked_plumbing_neighborhood :=
  Iff.rfl

/-- The all-ones point belongs to the positive powered chart for every exponent vector.
Source: `marked_plumbing_basepoint` and `one_pow`. -/
theorem marked_root_plumbing_one_mem (e : Fin 17 → ℕ) :
    (1 : Fin 17 → ℂ) ∈ marked_smoothing_domain (markedRootPlumbingChart e) := by
  constructor
  · change (fun j ↦ (1 : Fin 17 → ℂ) j ^ e j) ∈ marked_plumbing_neighborhood
    have hpower : (fun j ↦ (1 : Fin 17 → ℂ) j ^ e j) = 1 := by
      funext j
      simp only [Pi.one_apply, one_pow]
    rw [hpower]
    exact marked_plumbing_basepoint.val.property
  · intro j
    change 0 < (1 : ℂ).re
    rw [Complex.one_re]
    exact zero_lt_one

example : (1 : Fin 17 → ℂ) ∈
    marked_smoothing_domain (markedRootPlumbingChart markedRootPlumbingExponent) :=
  marked_root_plumbing_one_mem markedRootPlumbingExponent

/-- Use the printed ordered root tuple and the powered Appendix A branch positions.
Source: `marked_plumbing_distinct` and the construction in `marked_plumbing_slit_indices`. -/
def markedRootPlumbingSelector (e : Fin 17 → ℕ)
    (t : marked_smoothing_domain (markedRootPlumbingChart e)) : PrintedCoverIndex :=
  letI := Classical.propDecidable
  ⟨printedMonodromy, Relation.EqvGen.refl _, markedPlumbingBaseBranches e t,
    markedPlumbingBaseBranches_injective e t,
    if t.val = 1 then none else some (markedPlumbingBasePresentation e t)⟩

example (e : Fin 17 → ℕ) (t : marked_smoothing_domain (markedRootPlumbingChart e)) :
    (markedPrintedGeometricPrymFamily.cover (markedRootPlumbingSelector e t)).branch =
      marked_plumbing_branches (fun j ↦ t.val j ^ e j) :=
  (markedPrintedCover_marking (markedRootPlumbingSelector e t)).2

/-- The unit disc rescaling inside the powered polydisc.
Source: The Appendix A radius `1001 / 1000` in `marked_plumbing_neighborhood`. -/
def markedRootPlumbingRadius : ℝ := 1

example : 0 < markedRootPlumbingRadius := zero_lt_one

/-- Take the constant positive imaginary lift for the rescaled boundary reference.
Source: `boundary_cover`, the exponential map on the upper half-plane. -/
def markedRootPlumbingReference : ℍ := UpperHalfPlane.I

example : markedRootPlumbingReference = UpperHalfPlane.I := rfl

end HodgeLean.Foundations.Program.G34Native
