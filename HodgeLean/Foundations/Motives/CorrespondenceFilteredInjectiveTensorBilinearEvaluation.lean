module

public import HodgeLean.Foundations.Motives.CorrespondenceFilteredInjectiveTensorBilinear
public import HodgeLean.Foundations.Motives.CorrespondenceInjectiveHypercohomologyTensorEvaluation
public import HodgeLean.Foundations.Motives.CorrespondenceFilteredInjectiveGlobalCycleRepresents
public import HodgeLean.Foundations.Motives.CorrespondenceFilteredInjectiveTensorClass

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- The actual bilinear operation equals the tensor class built from the selected cocycles. -/
theorem filteredHolomorphicDeRhamInjectiveTensorBilinear_apply
    (X : Over (Spec ↧ℂ)) (d p q n m : ℕ) [SmoothOfRelativeDimension d X.hom]
    (α : ℍ^(n : ℤ)(X; filteredHolomorphicDeRhamSheafComplexInt X d p))
    (β : ℍ^(m : ℤ)(X; filteredHolomorphicDeRhamSheafComplexInt X d q)) :
    filteredHolomorphicDeRhamInjectiveTensorBilinear X d p q n m α β =
      filteredHolomorphicDeRhamInjectiveTensorClass X d p q n m α β := by
  letI : CochainComplex.IsKInjective
      ((filteredHolomorphicDeRhamInjectiveResolution X d p).complex.extend
        ComplexShape.embeddingUpNat) :=
    filteredHolomorphicDeRhamInjectiveComplexInt_isKInjective X d p
  letI : CochainComplex.IsKInjective
      ((filteredHolomorphicDeRhamInjectiveResolution X d q).complex.extend
        ComplexShape.embeddingUpNat) :=
    filteredHolomorphicDeRhamInjectiveComplexInt_isKInjective X d q
  change injectiveHypercohomologyTensorProduct X _ _ n m
    (hypercohomologyMap X (filteredHolomorphicDeRhamInjectiveReplacementInt X d p) (n : ℤ) α)
    (hypercohomologyMap X (filteredHolomorphicDeRhamInjectiveReplacementInt X d q) (m : ℤ) β) = _
  rw [← filteredHolomorphicDeRhamInjectiveGlobalCycle_represents X d p n α,
    ← filteredHolomorphicDeRhamInjectiveGlobalCycle_represents X d q m β]
  exact injectiveHypercohomologyTensorProduct_apply X _ _ n m
    (filteredHolomorphicDeRhamInjectiveGlobalCycle X d p n α)
    (filteredHolomorphicDeRhamInjectiveGlobalCycle X d q m β)

end HodgeLean.Foundations.Motives
