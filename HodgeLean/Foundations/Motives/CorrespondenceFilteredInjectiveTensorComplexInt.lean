module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredInjectiveTensorComparison

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives

/-- The actual sheafified tensor of selected injective replacements, extended to integer degrees. -/
def filteredHolomorphicDeRhamInjectiveTensorComplexInt
    (X : Over (Spec ↧ℂ)) (d p q : ℕ) [SmoothOfRelativeDimension d X.hom] :
    CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of (ComplexPoint X))) ℤ :=
  let Y := TopCat.of (ComplexPoint X)
  let R := filteredHolomorphicDeRhamInjectiveResolution X d p
  let S := filteredHolomorphicDeRhamInjectiveResolution X d q
  ((additiveSheafificationComplexFunctor Y).obj
    (additiveTensorPresheafComplex Y
      (((TopCat.Sheaf.forget AddCommGrpCat Y).mapHomologicalComplex (.up ℕ)).obj R.complex)
      (((TopCat.Sheaf.forget AddCommGrpCat Y).mapHomologicalComplex (.up ℕ)).obj S.complex))).extend
        ComplexShape.embeddingUpNat

end HodgeLean.Foundations.Motives
