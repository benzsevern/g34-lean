module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredTensorResolutionHypercohomology

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives

/-- The actual tensor-resolution equivalence is induced by the literal comparison map. -/
theorem filteredHolomorphicDeRhamTensorResolutionHypercohomologyEquiv_apply
    (X : Over (Spec ↧ℂ)) (d p q : ℕ) [SmoothOfRelativeDimension d X.hom] (n : ℤ)
    (α : ℍ^n(X; filteredHolomorphicDeRhamTensorSheafComplexInt X d p q)) :
    filteredHolomorphicDeRhamTensorResolutionHypercohomologyEquiv X d p q n α =
      hypercohomologyMap X (filteredHolomorphicDeRhamInjectiveTensorComparisonInt X d p q) n α :=
  rfl

end HodgeLean.Foundations.Motives
