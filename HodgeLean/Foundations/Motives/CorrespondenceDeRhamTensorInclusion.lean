module

public import HodgeLean.Foundations.Motives.CorrespondenceDeRhamTensorPresheafComplex
public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveTensorZero

@[expose] public section

/-! # Summand maps in the actual holomorphic tensor complex
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

/-- Inclusion of one pair of form degrees into its actual total tensor degree. -/
def holomorphicDeRhamTensorInclusion (X : Over (Spec ↧ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] (p q n : ℕ) (h : p + q = n) :
    additiveTensorPresheaf (holomorphicDeRhamPresheaf X d p)
        (holomorphicDeRhamPresheaf X d q) ⟶
      (holomorphicDeRhamTensorPresheafComplex X d).X n := by
  let C := Opens (TopCat.of (ComplexPoint X))
  letI := additiveTensorPresheafBifunctor_preservesZero C
  letI := additiveTensorPresheafBifunctor_obj_preservesZero C
  exact HomologicalComplex.ιMapBifunctor (holomorphicDeRhamPresheafComplex X d)
    (holomorphicDeRhamPresheafComplex X d) (additiveTensorPresheafBifunctor C)
    (ComplexShape.up ℕ) p q n h

end HodgeLean.Foundations.Motives
