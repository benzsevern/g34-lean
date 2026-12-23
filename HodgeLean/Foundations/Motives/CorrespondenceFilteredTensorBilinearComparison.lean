module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredTensorBilinear

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- The actual comparison sends the filtered tensor bilinear operation to the resolution tensor operation. -/
theorem filteredHolomorphicDeRhamTensorBilinear_comparison
    (X : Over (Spec ↧ℂ)) (d p q n m : ℕ) [SmoothOfRelativeDimension d X.hom]
    (α : ℍ^(n : ℤ)(X; filteredHolomorphicDeRhamSheafComplexInt X d p))
    (β : ℍ^(m : ℤ)(X; filteredHolomorphicDeRhamSheafComplexInt X d q)) :
    hypercohomologyMap X (filteredHolomorphicDeRhamInjectiveTensorComparisonInt X d p q)
      ((n + m : ℕ) : ℤ) (filteredHolomorphicDeRhamTensorBilinear X d p q n m α β) =
      filteredHolomorphicDeRhamInjectiveTensorBilinear X d p q n m α β := by
  letI : QuasiIso (filteredHolomorphicDeRhamInjectiveTensorComparisonInt X d p q) :=
    filteredHolomorphicDeRhamInjectiveTensorComparisonInt_quasiIso X d p q
  exact (hypercohomologyQuasiIsoLinearEquiv X
    (filteredHolomorphicDeRhamInjectiveTensorComparisonInt X d p q)
    ((n + m : ℕ) : ℤ)).apply_symm_apply _

end HodgeLean.Foundations.Motives
