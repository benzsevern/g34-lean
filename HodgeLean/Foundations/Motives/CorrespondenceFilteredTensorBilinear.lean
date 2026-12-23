module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredInjectiveTensorBilinear
public import HodgeLean.Foundations.Motives.CorrespondenceHypercohomologyQuasiIsoLinearEquiv
public import HodgeLean.Foundations.Motives.CorrespondenceFilteredTensorResolutionHypercohomology

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- The actual integer-bilinear tensor operation valued in the original filtered tensor complex. -/
def filteredHolomorphicDeRhamTensorBilinear
    (X : Over (Spec ↧ℂ)) (d p q n m : ℕ) [SmoothOfRelativeDimension d X.hom] :
    ℍ^(n : ℤ)(X; filteredHolomorphicDeRhamSheafComplexInt X d p) →ₗ[ℤ]
    ℍ^(m : ℤ)(X; filteredHolomorphicDeRhamSheafComplexInt X d q) →ₗ[ℤ]
    ℍ^((n + m : ℕ) : ℤ)(X; filteredHolomorphicDeRhamTensorSheafComplexInt X d p q) := by
  letI : QuasiIso (filteredHolomorphicDeRhamInjectiveTensorComparisonInt X d p q) :=
    filteredHolomorphicDeRhamInjectiveTensorComparisonInt_quasiIso X d p q
  exact (filteredHolomorphicDeRhamInjectiveTensorBilinear X d p q n m).compr₂
    (hypercohomologyQuasiIsoLinearEquiv X
      (filteredHolomorphicDeRhamInjectiveTensorComparisonInt X d p q)
      ((n + m : ℕ) : ℤ)).symm.toLinearMap

end HodgeLean.Foundations.Motives
