module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymMotionProofs
import Mathlib.Tactic.NormNum

/-! Implication from a label-equivariant punctured lift over an ambient branch motion
to its compact extension. -/

@[expose] public section

noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

set_option maxHeartbeats 400000 in
/-- Fill the two sets of omitted points while retaining the moving sphere
projection and the labelled deck action.
Source: `b6m_topological_filling_comparison` applied to the source projection
postcomposed with the ambient move, and `compact_cover_extend_labelled`. -/
theorem compact_cover_extend_over_motion {G : Type} [Group G] [Finite G] {r : ℕ}
    (C D : GaloisCurveCover G r)
    (m : OnePoint ℂ ≃ₜ OnePoint ℂ) (A : C.puncturedSurface ≃ₜ D.puncturedSurface)
    (hbase : ∀ z, (D.puncturedMap (A z)).val = m (C.puncturedMap z).val)
    (hdeck : ∀ (g : G) z, A (g • z) = g • A z) :
    Nonempty {E : C.C ≃ₜ D.C //
      (∀ z : C.puncturedSurface, E z.val = (A z).val) ∧
      (∀ x, D.map (E x) = m (C.map x)) ∧
      ∀ (g : G) x, E (g • x) = g • E x} :=
  compact_cover_extend_over_motion_aux C D m A hbase hdeck

/-- Select one compact endpoint identification, retaining the specified lift.
Source: `compact_cover_extend_over_motion` and `Classical.choice`. -/
def compactCoverMove {G : Type} [Group G] [Finite G] {r : ℕ}
    (C D : GaloisCurveCover G r)
    (m : OnePoint ℂ ≃ₜ OnePoint ℂ) (A : C.puncturedSurface ≃ₜ D.puncturedSurface)
    (hbase : ∀ z, (D.puncturedMap (A z)).val = m (C.puncturedMap z).val)
    (hdeck : ∀ (g : G) z, A (g • z) = g • A z) :
    {E : C.C ≃ₜ D.C //
      (∀ z : C.puncturedSurface, E z.val = (A z).val) ∧
      (∀ x, D.map (E x) = m (C.map x)) ∧
      ∀ (g : G) x, E (g • x) = g • E x} :=
  Classical.choice (compact_cover_extend_over_motion C D m A hbase hdeck)

example {G : Type} [Group G] [Finite G] {r : ℕ} (C : GaloisCurveCover G r) (x : C.C) :
    C.map ((compactCoverMove C C (Homeomorph.refl _) (Homeomorph.refl _)
      (fun _ ↦ rfl) (fun _ _ ↦ rfl)).val x) = C.map x :=
  (compactCoverMove C C (Homeomorph.refl _) (Homeomorph.refl _) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl)).property.2.1 x

-- Local degree-two model at a moved branch point. Both sphere maps are evaluated
-- in the same affine coordinate, and the sheet is signed by the punctured lift.
example :
    let source : ℚ → ℚ := fun z ↦ z ^ 2
    let target : ℚ → ℚ := fun z ↦ 3 + z ^ 2
    let move : ℚ → ℚ := fun q ↦ q + 3
    let lift : ℚ → ℚ := fun z ↦ -z
    target (lift 0) = 3 ∧ move (source 0) = 3 ∧
    target (lift 2) = 7 ∧ move (source 2) = 7 ∧
    lift (-2) = 2 ∧ -(lift 2) = 2 ∧ lift 2 ≠ 2 ∧ target (lift 2) ≠ source 2 := by
  norm_num

end HodgeLean.Foundations.Program.G34Native
