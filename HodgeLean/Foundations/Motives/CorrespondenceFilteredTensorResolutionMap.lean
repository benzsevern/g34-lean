module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredDeRhamTensorComplex
public import HodgeLean.Foundations.Motives.CorrespondenceTensorPresheafComplexMap
public import HodgeLean.Foundations.Motives.CorrespondencePresheafComplexToSheaf

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

/-- The actual filtered tensor complex maps to the sheafified tensor of two sheaf complex targets. -/
def filteredHolomorphicDeRhamTensorComparison
    (X : Over (Spec ↧ℂ)) (d p q : ℕ) [SmoothOfRelativeDimension d X.hom]
    (I J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of (ComplexPoint X))) ℕ)
    (f : (additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj
      (filteredHolomorphicDeRhamPresheafComplex X d p) ⟶ I)
    (g : (additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj
      (filteredHolomorphicDeRhamPresheafComplex X d q) ⟶ J) :
    (additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj
      (filteredHolomorphicDeRhamTensorPresheafComplex X d p q) ⟶
    (additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj
      (additiveTensorPresheafComplex (TopCat.of (ComplexPoint X))
        (((TopCat.Sheaf.forget AddCommGrpCat (TopCat.of (ComplexPoint X))).mapHomologicalComplex
          (.up ℕ)).obj I)
        (((TopCat.Sheaf.forget AddCommGrpCat (TopCat.of (ComplexPoint X))).mapHomologicalComplex
          (.up ℕ)).obj J)) :=
  (additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).map
    (additiveTensorPresheafComplexMap (TopCat.of (ComplexPoint X))
      (additivePresheafComplexToSheaf _ (filteredHolomorphicDeRhamPresheafComplex X d p) I f)
      (additivePresheafComplexToSheaf _ (filteredHolomorphicDeRhamPresheafComplex X d q) J g))

end HodgeLean.Foundations.Motives
