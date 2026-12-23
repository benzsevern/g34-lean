module

public import HodgeLean.Foundations.Motives.CorrespondenceDeRhamTensorPresheafComplex
public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveTensorZero

@[expose] public section

/-! # Degree components of actual de Rham complex multiplication
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

/-- Multiplication on each summand induces a map out of the actual total tensor degree. -/
def holomorphicDeRhamComplexProductComponent (X : Over (Spec ↧ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] (n : ℕ) :
    (holomorphicDeRhamTensorPresheafComplex X d).X n ⟶
      (holomorphicDeRhamPresheafComplex X d).X n := by
  let C := Opens (TopCat.of (ComplexPoint X))
  letI := additiveTensorPresheafBifunctor_preservesZero C
  letI := additiveTensorPresheafBifunctor_obj_preservesZero C
  exact HomologicalComplex.mapBifunctorDesc
    (fun p q h => holomorphicDeRhamPresheafProductOf X d h)

end HodgeLean.Foundations.Motives
