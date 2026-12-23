module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredTensorResolutionHypercohomologyMap

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives

/-- Inverting the actual tensor-resolution equivalence gives a class whose comparison image is prescribed. -/
theorem filteredHolomorphicDeRhamTensorResolutionHypercohomologyEquiv_symm_map
    (X : Over (Spec ↧ℂ)) (d p q : ℕ) [SmoothOfRelativeDimension d X.hom] (n : ℤ)
    (β : ℍ^n(X; filteredHolomorphicDeRhamInjectiveTensorComplexInt X d p q)) :
    hypercohomologyMap X (filteredHolomorphicDeRhamInjectiveTensorComparisonInt X d p q) n
      ((filteredHolomorphicDeRhamTensorResolutionHypercohomologyEquiv X d p q n).symm β) = β :=
  (filteredHolomorphicDeRhamTensorResolutionHypercohomologyEquiv X d p q n).apply_symm_apply β

end HodgeLean.Foundations.Motives
