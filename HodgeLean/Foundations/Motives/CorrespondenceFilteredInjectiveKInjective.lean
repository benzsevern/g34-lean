module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredInjectiveComplexInt
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- The selected filtered holomorphic injective replacement is K-injective in integer degrees. -/
theorem filteredHolomorphicDeRhamInjectiveComplexInt_isKInjective
    (X : Over (Spec ↧ℂ)) (d p : ℕ) [SmoothOfRelativeDimension d X.hom] :
    (filteredHolomorphicDeRhamInjectiveComplexInt X d p).IsKInjective := by
  let R := filteredHolomorphicDeRhamInjectiveResolution X d p
  letI := R.injective
  exact inferInstanceAs (CochainComplex.IsKInjective (R.complex.extend ComplexShape.embeddingUpNat))

end HodgeLean.Foundations.Motives
