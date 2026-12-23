module

public import HodgeLean.Foundations.Motives.CorrespondenceDeRhamPresheafProductDifferential
public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveTensorBifunctorInstances
public import Mathlib.Algebra.Homology.Bifunctor
public import HodgeLean.Foundations.Motives.CorrespondenceUpNatTensorSigns
public import Mathlib.Algebra.Category.Grp.Colimits

@[expose] public section

/-! # The total tensor complex of actual holomorphic presheaves
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

/-- The total complex built from the actual sectionwise integer tensor product. -/
def holomorphicDeRhamTensorPresheafComplex (X : Over (Spec ↧ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] :
    CochainComplex (TopCat.Presheaf AddCommGrpCat (TopCat.of (ComplexPoint X))) ℕ := by
  let C := Opens (TopCat.of (ComplexPoint X))
  letI := additiveTensorPresheafBifunctor_additive C
  letI := additiveTensorPresheafBifunctor_obj_additive C
  exact HomologicalComplex.mapBifunctor (holomorphicDeRhamPresheafComplex X d)
    (holomorphicDeRhamPresheafComplex X d)
    (additiveTensorPresheafBifunctor (Opens (TopCat.of (ComplexPoint X))))
    (ComplexShape.up ℕ)

end HodgeLean.Foundations.Motives
