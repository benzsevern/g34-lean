module

public import HodgeLean.Foundations.Motives.CorrespondenceInjectiveHypercohomologyTensorProduct
public import HodgeLean.Foundations.Motives.CorrespondenceFilteredInjectiveGlobalCycle

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- The actual integer-bilinear tensor map on filtered classes through the selected injective replacements. -/
def filteredHolomorphicDeRhamInjectiveTensorBilinear
    (X : Over (Spec ↧ℂ)) (d p q n m : ℕ) [SmoothOfRelativeDimension d X.hom] :
    ℍ^(n : ℤ)(X; filteredHolomorphicDeRhamSheafComplexInt X d p) →ₗ[ℤ]
    ℍ^(m : ℤ)(X; filteredHolomorphicDeRhamSheafComplexInt X d q) →ₗ[ℤ]
    ℍ^((n + m : ℕ) : ℤ)(X;
      (additiveSheafTensorComplex (TopCat.of (ComplexPoint X))
        (filteredHolomorphicDeRhamInjectiveResolution X d p).complex
        (filteredHolomorphicDeRhamInjectiveResolution X d q).complex).extend
          ComplexShape.embeddingUpNat) := by
  letI : CochainComplex.IsKInjective
      ((filteredHolomorphicDeRhamInjectiveResolution X d p).complex.extend
        ComplexShape.embeddingUpNat) :=
    filteredHolomorphicDeRhamInjectiveComplexInt_isKInjective X d p
  letI : CochainComplex.IsKInjective
      ((filteredHolomorphicDeRhamInjectiveResolution X d q).complex.extend
        ComplexShape.embeddingUpNat) :=
    filteredHolomorphicDeRhamInjectiveComplexInt_isKInjective X d q
  exact (injectiveHypercohomologyTensorProduct X
    (filteredHolomorphicDeRhamInjectiveResolution X d p).complex
    (filteredHolomorphicDeRhamInjectiveResolution X d q).complex n m).compl₁₂
    (hypercohomologyMap X (filteredHolomorphicDeRhamInjectiveReplacementInt X d p)
      (n : ℤ)).toIntLinearMap
    (hypercohomologyMap X (filteredHolomorphicDeRhamInjectiveReplacementInt X d q)
      (m : ℤ)).toIntLinearMap

end HodgeLean.Foundations.Motives
