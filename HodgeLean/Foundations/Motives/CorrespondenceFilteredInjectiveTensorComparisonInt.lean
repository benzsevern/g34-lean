module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredInjectiveTensorComplexInt
public import HodgeLean.Foundations.Motives.CorrespondenceFilteredDeRhamTensorSheafInt

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives

/-- The actual filtered tensor comparison with selected injective replacements in integer degrees. -/
def filteredHolomorphicDeRhamInjectiveTensorComparisonInt
    (X : Over (Spec ↧ℂ)) (d p q : ℕ) [SmoothOfRelativeDimension d X.hom] :
    filteredHolomorphicDeRhamTensorSheafComplexInt X d p q ⟶
      filteredHolomorphicDeRhamInjectiveTensorComplexInt X d p q :=
  HomologicalComplex.extendMap
    (filteredHolomorphicDeRhamInjectiveTensorComparison X d p q) ComplexShape.embeddingUpNat

end HodgeLean.Foundations.Motives
