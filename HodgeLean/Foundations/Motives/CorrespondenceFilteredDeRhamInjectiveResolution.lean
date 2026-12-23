module

public import HodgeLean.Foundations.Motives.CorrespondenceInjectiveComplexResolution
public import HodgeLean.Foundations.Motives.CorrespondenceFilteredDeRhamPresheafComplex
public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveSheafificationComplex
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- An actual injective replacement of the sheafified filtered holomorphic complex. -/
def filteredHolomorphicDeRhamInjectiveResolution
    (X : Over (Spec ↧ℂ)) (d p : ℕ) [SmoothOfRelativeDimension d X.hom] :
    NonnegativeInjectiveComplexResolution
      ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj
        (filteredHolomorphicDeRhamPresheafComplex X d p)) :=
  nonnegativeInjectiveComplexResolution _

end HodgeLean.Foundations.Motives
