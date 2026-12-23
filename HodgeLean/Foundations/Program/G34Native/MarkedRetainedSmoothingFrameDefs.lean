module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedRetainedSmoothingMarkingDefs
public import HodgeLean.Foundations.Program.BoundaryPeriod.BoundaryGraphTransition

@[expose] public section

noncomputable section
open HodgeLean.Papers
open scoped BigOperators Matrix

namespace HodgeLean.Foundations.Program.G34Native.RetainedSmoothingFrame

open MarkedFullSlitMarking (positiveMark printedPlane printedUntwist)

local notation "Base" => (Fin 17 → ℂ)
local notation "Block" => (Fin 4 → ℂ)
local notation "W" => retainedSmoothingW
local notation "s" => retainedSmoothingSelector

set_option maxHeartbeats 400000 in
/-- The period used by the normalized positive marking on the retained slit.
Source: G34 v1.5, §8.2, Lemma 8.3 and the proof of Proposition 8.5 (checked against source). -/
-- choice-def: use the same common rational marking as the positive graph coordinates.
def period : Base → Fin (4 ^ 2) → ℂ := by
  let periodOf (U : TopologicalSpace.Opens Base) (select : marked_smoothing_domain U → PrintedCoverIndex) :
      Base → Fin (4 ^ 2) → ℂ :=
    let referencePeriod : wtr_Domain 4 := ⟨0, wtr_zero_mem 4⟩
    let h := marked_slit_common_rational_marking U select referencePeriod
    (marked_normalized_positive_slit_period U select referencePeriod
      h.choose h.choose_spec.1 h.choose_spec.2).val
  exact periodOf W s

/-- Transport the standard period frame through the inverse logarithmic action.
Source: G34 v1.5, §8.2, Lemma 8.3 and the proof of Proposition 8.5 (checked against source). -/
def frame (ε : ℤ) (c : Fin 17 → ℕ) (t : Base) : Block →L[ℂ] Block × Block :=
  (printedUntwist ε c t).toContinuousLinearMap.comp
    (boundary_graphInclusion ((Matrix.toLin' (wtr_toMat 4 (period t))).toContinuousLinearMap))

/-- The matrix of the first projection of the transported frame.
Source: G34 v1.5, §8.2, Lemma 8.3 and the proof of Proposition 8.5 (checked against source). -/
def head (ε : ℤ) (c : Fin 17 → ℕ) (t : Base) : Matrix (Fin 4) (Fin 4) ℂ :=
  LinearMap.toMatrix' (((ContinuousLinearMap.fst ℂ Block Block).comp (frame ε c t)).toLinearMap)

/-- The matrix of the second projection of the transported frame.
Source: G34 v1.5, §8.2, Lemma 8.3 and the proof of Proposition 8.5 (checked against source). -/
def tail (ε : ℤ) (c : Fin 17 → ℕ) (t : Base) : Matrix (Fin 4) (Fin 4) ℂ :=
  LinearMap.toMatrix' (((ContinuousLinearMap.snd ℂ Block Block).comp (frame ε c t)).toLinearMap)

/-- The largest open subset of the retained positive slit with invertible frame head.
Source: G34 v1.5, §8.1, Lemma 8.2 and §8.2, Lemma 8.3 (checked against source). -/
def unitWindow (ε : ℤ) (c : Fin 17 → ℕ) : TopologicalSpace.Opens Base :=
  ⟨interior {t | t ∈ marked_smoothing_domain W ∧
    IsUnit ((ContinuousLinearMap.fst ℂ Block Block).comp (frame ε c t))}, isOpen_interior⟩

example (ε : ℤ) (c : Fin 17 → ℕ) : IsOpen (unitWindow ε c : Set Base) :=
  (unitWindow ε c).isOpen

example (ε : ℤ) (c : Fin 17 → ℕ) (t : Base) : frame ε c t 0 = 0 := map_zero _

#print axioms period
#print axioms frame
#print axioms head
#print axioms tail
#print axioms unitWindow

end HodgeLean.Foundations.Program.G34Native.RetainedSmoothingFrame
