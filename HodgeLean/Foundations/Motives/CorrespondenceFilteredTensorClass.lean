module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredInjectiveTensorClass
public import HodgeLean.Foundations.Motives.CorrespondenceFilteredTensorResolutionHypercohomology

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives

/-- The class on the actual filtered tensor source obtained from the selected global tensor cocycle. -/
def filteredHolomorphicDeRhamTensorClass
    (X : Over (Spec ↧ℂ)) (d p q n m : ℕ) [SmoothOfRelativeDimension d X.hom]
    (α : ℍ^(n : ℤ)(X; filteredHolomorphicDeRhamSheafComplexInt X d p))
    (β : ℍ^(m : ℤ)(X; filteredHolomorphicDeRhamSheafComplexInt X d q)) :
    ℍ^((n + m : ℕ) : ℤ)(X; filteredHolomorphicDeRhamTensorSheafComplexInt X d p q) :=
  (filteredHolomorphicDeRhamTensorResolutionHypercohomologyEquiv X d p q
    ((n + m : ℕ) : ℤ)).symm (filteredHolomorphicDeRhamInjectiveTensorClass X d p q n m α β)

end HodgeLean.Foundations.Motives
