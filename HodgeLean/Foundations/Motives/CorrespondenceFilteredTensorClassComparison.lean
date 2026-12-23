module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredTensorClass
public import HodgeLean.Foundations.Motives.CorrespondenceFilteredTensorResolutionClassLift

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives

/-- The actual tensor-source class has the prescribed selected cocycle class under the comparison. -/
theorem filteredHolomorphicDeRhamTensorClass_comparison
    (X : Over (Spec ↧ℂ)) (d p q n m : ℕ) [SmoothOfRelativeDimension d X.hom]
    (α : ℍ^(n : ℤ)(X; filteredHolomorphicDeRhamSheafComplexInt X d p))
    (β : ℍ^(m : ℤ)(X; filteredHolomorphicDeRhamSheafComplexInt X d q)) :
    hypercohomologyMap X (filteredHolomorphicDeRhamInjectiveTensorComparisonInt X d p q)
      ((n + m : ℕ) : ℤ) (filteredHolomorphicDeRhamTensorClass X d p q n m α β) =
    filteredHolomorphicDeRhamInjectiveTensorClass X d p q n m α β :=
  filteredHolomorphicDeRhamTensorResolutionHypercohomologyEquiv_symm_map X d p q
    ((n + m : ℕ) : ℤ) (filteredHolomorphicDeRhamInjectiveTensorClass X d p q n m α β)

end HodgeLean.Foundations.Motives
