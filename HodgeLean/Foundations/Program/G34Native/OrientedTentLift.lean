module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.OrientedTentLiftProofs

/-! Replace the specified lift of a centred round by an oriented representative with the same integral action.
-/

public section

noncomputable section

open HodgeLean.Foundations.Program
open scoped Manifold ContDiff

namespace HodgeLean.Foundations.Program.G34Native.OrientedTentLift

open MarkedFullBaseChart (position)
open MarkedFullBaseGlobalSheet (centreCover radius)
open MarkedFullBaseMatchedCrossings (IsOrientedC1)

/-- Replace the specified lift of a centred round by an oriented representative with the same integral action.
Source: G34 v1.5, §3.2, Lemma 3.5 (flatness application). -/
theorem orientedC1_representative_of_tentLift (a b : boundary_punctured 17)
    (hv : ∀ j, ‖position b j - position a j‖ < radius a)
    (e : (centreCover a).C ≃ₜ (centreCover b).C)
    (he : ∀ x, (centreCover b).map (e x) =
      OnePoint.map (b65x_round (position a) (fun j ↦ position b j - position a j)
        (radius a)) ((centreCover a).map x)) :
    ∃ E : (centreCover a).C ≃ₜ (centreCover b).C,
      b6m_H1Equiv E = b6m_H1Equiv e ∧ IsOrientedC1 E :=
  orientedC1_representative_of_tentLift_aux a b hv e he

#print axioms orientedC1_representative_of_tentLift
