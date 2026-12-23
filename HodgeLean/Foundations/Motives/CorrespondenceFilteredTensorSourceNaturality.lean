module

public import HodgeLean.Foundations.Motives.CorrespondencePresheafResolutionTensorNaturality
public import HodgeLean.Foundations.Motives.CorrespondenceFilteredTensorBilinear

@[expose] public section

/-! # Naturality of actual filtered tensor classes
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual filtered tensor bilinear operation follows maps of both filtered presheaf sources. -/
theorem filteredHolomorphicDeRhamTensorBilinear_source_naturality
    (X : Over (Spec ↧ℂ)) (d p q p' q' n m : ℕ) [SmoothOfRelativeDimension d X.hom]
    (u : filteredHolomorphicDeRhamPresheafComplex X d p ⟶
      filteredHolomorphicDeRhamPresheafComplex X d p')
    (v : filteredHolomorphicDeRhamPresheafComplex X d q ⟶
      filteredHolomorphicDeRhamPresheafComplex X d q')
    (α : ℍ^(n : ℤ)(X; filteredHolomorphicDeRhamSheafComplexInt X d p))
    (β : ℍ^(m : ℤ)(X; filteredHolomorphicDeRhamSheafComplexInt X d q)) :
    hypercohomologyMap X (HomologicalComplex.extendMap
      ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).map
        (additiveTensorPresheafComplexMap (TopCat.of (ComplexPoint X)) u v))
          ComplexShape.embeddingUpNat) ((n + m : ℕ) : ℤ)
      (filteredHolomorphicDeRhamTensorBilinear X d p q n m α β) =
    filteredHolomorphicDeRhamTensorBilinear X d p' q' n m
      (hypercohomologyMap X (HomologicalComplex.extendMap
        ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).map u)
          ComplexShape.embeddingUpNat) (n : ℤ) α)
      (hypercohomologyMap X (HomologicalComplex.extendMap
        ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).map v)
          ComplexShape.embeddingUpNat) (m : ℤ) β) := by
  let R := filteredHolomorphicDeRhamInjectiveResolution X d p
  let R' := filteredHolomorphicDeRhamInjectiveResolution X d p'
  let S := filteredHolomorphicDeRhamInjectiveResolution X d q
  let S' := filteredHolomorphicDeRhamInjectiveResolution X d q'
  letI : QuasiIso (HomologicalComplex.extendMap
      (additivePresheafTensorComparison (TopCat.of (ComplexPoint X))
        (filteredHolomorphicDeRhamPresheafComplex X d p)
        (filteredHolomorphicDeRhamPresheafComplex X d q) R.complex S.complex R.ι S.ι)
      ComplexShape.embeddingUpNat) := by
    change QuasiIso (filteredHolomorphicDeRhamInjectiveTensorComparisonInt X d p q)
    exact filteredHolomorphicDeRhamInjectiveTensorComparisonInt_quasiIso X d p q
  letI : QuasiIso (HomologicalComplex.extendMap
      (additivePresheafTensorComparison (TopCat.of (ComplexPoint X))
        (filteredHolomorphicDeRhamPresheafComplex X d p')
        (filteredHolomorphicDeRhamPresheafComplex X d q') R'.complex S'.complex R'.ι S'.ι)
      ComplexShape.embeddingUpNat) := by
    change QuasiIso (filteredHolomorphicDeRhamInjectiveTensorComparisonInt X d p' q')
    exact filteredHolomorphicDeRhamInjectiveTensorComparisonInt_quasiIso X d p' q'
  exact presheafResolutionHypercohomologyTensorProduct_naturality X R R' S S' u v n m α β

end HodgeLean.Foundations.Motives
