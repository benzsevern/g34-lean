module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredInjectiveComplexInt

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives

/-- The actual map from a sheafified filtered holomorphic complex to its selected injective replacement. -/
def filteredHolomorphicDeRhamInjectiveReplacementInt
    (X : Over (Spec ↧ℂ)) (d p : ℕ) [SmoothOfRelativeDimension d X.hom] :
    ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj
      (filteredHolomorphicDeRhamPresheafComplex X d p)).extend ComplexShape.embeddingUpNat ⟶
    filteredHolomorphicDeRhamInjectiveComplexInt X d p :=
  HomologicalComplex.extendMap (filteredHolomorphicDeRhamInjectiveResolution X d p).ι
    ComplexShape.embeddingUpNat

end HodgeLean.Foundations.Motives
