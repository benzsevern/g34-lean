module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredDeRhamInjectiveResolution
public import HodgeLean.Foundations.Motives.CorrespondenceFilteredTensorResolutionMap

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives

/-- The actual filtered tensor map into the tensor of the selected injective replacements. -/
def filteredHolomorphicDeRhamInjectiveTensorComparison
    (X : Over (Spec ↧ℂ)) (d p q : ℕ) [SmoothOfRelativeDimension d X.hom] :=
  let R := filteredHolomorphicDeRhamInjectiveResolution X d p
  let S := filteredHolomorphicDeRhamInjectiveResolution X d q
  filteredHolomorphicDeRhamTensorComparison X d p q R.complex S.complex R.ι S.ι

end HodgeLean.Foundations.Motives
