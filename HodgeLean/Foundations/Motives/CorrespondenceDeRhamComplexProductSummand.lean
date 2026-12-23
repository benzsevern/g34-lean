module

public import HodgeLean.Foundations.Motives.CorrespondenceDeRhamComplexProductComponent
public import HodgeLean.Foundations.Motives.CorrespondenceDeRhamTensorInclusion

@[expose] public section

/-! # Actual multiplication on total tensor summands
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000

/-- The total degree map restricts to literal holomorphic multiplication on every summand. -/
@[reassoc]
theorem holomorphicDeRhamComplexProductComponent_summand (X : Over (Spec ↧ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] (p q n : ℕ) (h : p + q = n) :
    holomorphicDeRhamTensorInclusion X d p q n h ≫
        holomorphicDeRhamComplexProductComponent X d n =
      holomorphicDeRhamPresheafProductOf X d h := by
  let C := Opens (TopCat.of (ComplexPoint X))
  letI := additiveTensorPresheafBifunctor_preservesZero C
  letI := additiveTensorPresheafBifunctor_obj_preservesZero C
  exact HomologicalComplex.ι_mapBifunctorDesc
    (K₁ := holomorphicDeRhamPresheafComplex X d)
    (K₂ := holomorphicDeRhamPresheafComplex X d)
    (F := additiveTensorPresheafBifunctor C) (c := ComplexShape.up ℕ) (j := n)
    (fun p q h => holomorphicDeRhamPresheafProductOf X d h) p q h

end HodgeLean.Foundations.Motives
