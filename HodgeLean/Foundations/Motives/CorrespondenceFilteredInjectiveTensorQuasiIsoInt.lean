module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredInjectiveTensorComparisonInt
public import HodgeLean.Foundations.Motives.CorrespondenceFilteredInjectiveTensorQuasiIso

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint HomologicalComplex
namespace HodgeLean.Foundations.Motives

/-- The actual integer-indexed filtered tensor comparison is a quasi-isomorphism. -/
theorem filteredHolomorphicDeRhamInjectiveTensorComparisonInt_quasiIso
    (X : Over (Spec ↧ℂ)) (d p q : ℕ) [SmoothOfRelativeDimension d X.hom] :
    QuasiIso (filteredHolomorphicDeRhamInjectiveTensorComparisonInt X d p q) :=
  (quasiIso_extendMap_iff _ ComplexShape.embeddingUpNat).mpr
    (filteredHolomorphicDeRhamInjectiveTensorComparison_quasiIso X d p q)

end HodgeLean.Foundations.Motives
