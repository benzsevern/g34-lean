module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredDeRhamPresheafComplex

@[expose] public section

/-! # Total tensors of actual holomorphic degree cutoffs
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

/-- The actual total tensor complex formed from two holomorphic degree cutoffs. -/
def filteredHolomorphicDeRhamTensorPresheafComplex (X : Over (Spec ↧ℂ)) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] (p q : ℕ) :
    CochainComplex (TopCat.Presheaf AddCommGrpCat (TopCat.of (ComplexPoint X))) ℕ := by
  let C := Opens (TopCat.of (ComplexPoint X))
  letI := additiveTensorPresheafBifunctor_preservesZero C
  letI := additiveTensorPresheafBifunctor_obj_preservesZero C
  exact HomologicalComplex.mapBifunctor
    (filteredHolomorphicDeRhamPresheafComplex X d p)
    (filteredHolomorphicDeRhamPresheafComplex X d q)
    (additiveTensorPresheafBifunctor C) (ComplexShape.up ℕ)

end HodgeLean.Foundations.Motives
