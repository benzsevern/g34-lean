module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredTensorBilinearComparison
public import HodgeLean.Foundations.Motives.CorrespondenceFilteredInjectiveTensorBilinearEvaluation
public import HodgeLean.Foundations.Motives.CorrespondenceFilteredTensorClassComparison
public import HodgeLean.Foundations.Motives.CorrespondenceFilteredTensorResolutionHypercohomologyMap

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- The original actual filtered tensor class is the value of an integer-bilinear operation. -/
theorem filteredHolomorphicDeRhamTensorBilinear_apply
    (X : Over (Spec ↧ℂ)) (d p q n m : ℕ) [SmoothOfRelativeDimension d X.hom]
    (α : ℍ^(n : ℤ)(X; filteredHolomorphicDeRhamSheafComplexInt X d p))
    (β : ℍ^(m : ℤ)(X; filteredHolomorphicDeRhamSheafComplexInt X d q)) :
    filteredHolomorphicDeRhamTensorBilinear X d p q n m α β =
      filteredHolomorphicDeRhamTensorClass X d p q n m α β := by
  apply (filteredHolomorphicDeRhamTensorResolutionHypercohomologyEquiv X d p q
    ((n + m : ℕ) : ℤ)).injective
  rw [filteredHolomorphicDeRhamTensorResolutionHypercohomologyEquiv_apply,
    filteredHolomorphicDeRhamTensorBilinear_comparison,
    filteredHolomorphicDeRhamTensorResolutionHypercohomologyEquiv_apply,
    filteredHolomorphicDeRhamTensorClass_comparison,
    filteredHolomorphicDeRhamInjectiveTensorBilinear_apply]

end HodgeLean.Foundations.Motives
