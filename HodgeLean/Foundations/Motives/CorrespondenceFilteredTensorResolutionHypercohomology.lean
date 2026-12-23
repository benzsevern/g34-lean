module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredInjectiveTensorQuasiIsoInt
public import HodgeConjecture.Definitions.AlgebraicGeometry.Hodge.Filtration

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000

/-- The actual filtered tensor source and the tensor of selected injective replacements
have equivalent hypercohomology groups. -/
def filteredHolomorphicDeRhamTensorResolutionHypercohomologyEquiv
    (X : Over (Spec ↧ℂ)) (d p q : ℕ) [SmoothOfRelativeDimension d X.hom] (n : ℤ) :
    ℍ^n(X; filteredHolomorphicDeRhamTensorSheafComplexInt X d p q) ≃
      ℍ^n(X; filteredHolomorphicDeRhamInjectiveTensorComplexInt X d p q) :=
  Localization.SmallShiftedHom.postcompEquiv
    (filteredHolomorphicDeRhamInjectiveTensorComparisonInt X d p q)
    (by
      change QuasiIso
        (filteredHolomorphicDeRhamInjectiveTensorComparisonInt X d p q)
      exact filteredHolomorphicDeRhamInjectiveTensorComparisonInt_quasiIso X d p q)

end HodgeLean.Foundations.Motives
