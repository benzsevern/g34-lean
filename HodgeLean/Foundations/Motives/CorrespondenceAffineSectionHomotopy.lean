module

public import HodgeLean.Foundations.Motives.CorrespondenceAffineProductSectionPoints

@[expose] public section

/-! # Homotopy of the actual canonical affine family sections
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.Foundations
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The canonical maps from the original variety into any two affine fibres,
followed by their actual inclusions, are homotopic on complex points. -/
theorem affineProductSection_homotopy (X : Over (Spec ↧ℂ)) (a b : ℂ) :
    Nonempty (ContinuousMap.Homotopy (Point.continuousMap (affineProductSection X a))
      (Point.continuousMap (affineProductSection X b))) := by
  obtain ⟨H⟩ := complexLineProductSection_homotopy X a b
  let F := Point.continuousMap (affineProductOverIso X).inv
  let K := (ContinuousMap.Homotopy.refl F).comp H
  refine ⟨K.cast ?_ ?_⟩
  · apply ContinuousMap.ext
    intro x
    change Point.map (affineProductOverIso X).inv (complexLineProductSection X a x) = _
    rw [← affineProductSection_point]
    rw [← Point.map_comp_apply, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rfl
  · apply ContinuousMap.ext
    intro x
    change Point.map (affineProductOverIso X).inv (complexLineProductSection X b x) = _
    rw [← affineProductSection_point]
    rw [← Point.map_comp_apply, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rfl

#print axioms affineProductSection_homotopy
end HodgeLean.Foundations.Motives
