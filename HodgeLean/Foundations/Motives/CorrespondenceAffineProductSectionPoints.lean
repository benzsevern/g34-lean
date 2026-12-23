module

public import HodgeLean.Foundations.Motives.CorrespondenceAffineProductSection
public import HodgeLean.Foundations.Motives.CorrespondenceComplexLineSectionHomotopy

@[expose] public section

/-! # The canonical affine sections on actual complex points
-/
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.Foundations
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- Passing from the actual affine section to the product sends a complex
point to itself paired with the original evaluation point. -/
theorem affineProductSection_point (X : Over (Spec ↧ℂ)) (c : ℂ) (x : ComplexPoint X) :
    Point.map (affineProductSection X c ≫ (affineProductOverIso X).hom) x =
      complexLineProductSection X c x := by
  apply (complexPointProdHomeomorph X (Over.mk (a3b2_lineToBase ℂ))).injective
  rw [show (complexPointProdHomeomorph X (Over.mk (a3b2_lineToBase ℂ)))
    (complexLineProductSection X c x) = (x, complexLineEvaluationPoint c) from
      (complexPointProdHomeomorph X (Over.mk (a3b2_lineToBase ℂ))).apply_symm_apply _]
  apply Prod.ext
  · change x ≫ (affineProductSection X c ≫ (affineProductOverIso X).hom) ≫
      CartesianMonoidalCategory.fst X (Over.mk (a3b2_lineToBase ℂ)) = x
    rw [Category.assoc, affineProductSection_fst, Category.comp_id]
  · apply Over.OverMorphism.ext
    change x.left ≫ (affineProductSection X c ≫ (affineProductOverIso X).hom ≫
      CartesianMonoidalCategory.snd X (Over.mk (a3b2_lineToBase ℂ))).left =
        (complexLineEvaluationPoint c).left
    rw [affineProductSection_snd_left, ← Category.assoc, Over.w x]
    change (𝟙 _ ≫ a3b2_point ℂ c) = _
    rw [Category.id_comp, complexLineEvaluationPoint_left]

#print axioms affineProductSection_point
end HodgeLean.Foundations.Motives
