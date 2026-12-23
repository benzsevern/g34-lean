module

public import HodgeLean.Foundations.Motives.CorrespondenceResolutionTopComponent
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.ClosedPointDimension

@[expose] public section

/-! # Dimension of the literal reduced component
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
open HodgeLean.RealDefs HodgeLean.Adapters
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Every reduced component has the dimension prescribed by its ambient
codimension, measured on the literal component scheme.
Source: EGA IV, dimension formula for smooth morphisms over a field. -/
theorem cycleComponent_dimension_add_codimension (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (c : ℕ) (z : X.left) (hz : Order.coheight z = c) :
    dim (cycleComponent X.left z) + c = dim X.left ∧ c ≤ dim X.left := by
  let R : Over (Spec ↧ℂ) := Over.mk (cycleComponentι X.left z ≫ X.hom)
  letI : IsIntegral R.left := inferInstanceAs (IsIntegral (cycleComponent X.left z))
  letI : IsProjective R.hom := cycleComponent_projective X z
  letI : SmoothOfRelativeDimension (dim X.left) X.hom := inferInstance
  have hc : c ≤ dim X.left := by
    have h := SmoothOfRelativeDimension.coheight_le_complex
      (f := X.hom) (d := dim X.left) z
    rw [hz] at h
    exact_mod_cast h
  obtain ⟨y, _, hy⟩ := isClosed_univ.exists_closed_singleton
    (Set.univ_nonempty (α := R.left))
  have h₂ := cycleComponent_closedPoint_coheight_eq_sub (d := dim X.left) X z y hz hy
  have hh : Order.height z = ((dim X.left - c : ℕ) : ℕ∞) := by
    apply le_antisymm
    · exact SmoothOfRelativeDimension.height_le_sub_of_coheight_eq
        (f := X.hom) (d := dim X.left) z hz
    · have h := Order.coheight_le_krullDim y
      change (↑(Order.coheight y) : WithBot ℕ∞) ≤ Order.krullDim (cycleComponent X.left z) at h
      rw [orderKrullDim_cycleComponent, h₂] at h
      exact WithBot.coe_le_coe.mp h
  have hd : dim R.left = dim X.left - c := by
    change dim (cycleComponent X.left z) = _
    rw [dim, topologicalKrullDim_cycleComponent, hh]
    rfl
  change dim R.left + c = dim X.left ∧ c ≤ dim X.left
  exact ⟨by omega, hc⟩

#print axioms cycleComponent_dimension_add_codimension
end HodgeLean.Foundations.Motives
