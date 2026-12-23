module

public import HodgeLean.Foundations.Motives.CorrespondenceNaturalCutoffToZero
public import HodgeLean.Foundations.Motives.CorrespondenceFilteredDeRhamSheafComplexInt
public import HodgeLean.Foundations.Motives.CorrespondenceFilteredDeRhamTensorSheafInt
public import HodgeLean.Foundations.Motives.CorrespondenceTensorPresheafComplexMap

@[expose] public section

/-! # Actual filtered complexes mapped to their zero cutoffs
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- The actual integer-degree factor map from a holomorphic cutoff to its zero cutoff. -/
def filteredHolomorphicDeRhamCutoffToZeroInt (X : Over (Spec ↧ℂ))
    (d p : ℕ) [SmoothOfRelativeDimension d X.hom] :
    filteredHolomorphicDeRhamSheafComplexInt X d p ⟶ filteredHolomorphicDeRhamSheafComplexInt X d 0 :=
  HomologicalComplex.extendMap
    ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).map
      (naturalCochainCutoffToZero (holomorphicDeRhamPresheafComplex X d) p))
    ComplexShape.embeddingUpNat

/-- The actual integer-degree tensor map from two holomorphic cutoffs to their zero cutoffs. -/
def filteredHolomorphicDeRhamTensorToZeroInt (X : Over (Spec ↧ℂ))
    (d p q : ℕ) [SmoothOfRelativeDimension d X.hom] :
    filteredHolomorphicDeRhamTensorSheafComplexInt X d p q ⟶
      filteredHolomorphicDeRhamTensorSheafComplexInt X d 0 0 :=
  HomologicalComplex.extendMap
    ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).map
      (additiveTensorPresheafComplexMap (TopCat.of (ComplexPoint X))
        (naturalCochainCutoffToZero (holomorphicDeRhamPresheafComplex X d) p)
        (naturalCochainCutoffToZero (holomorphicDeRhamPresheafComplex X d) q)))
    ComplexShape.embeddingUpNat

end HodgeLean.Foundations.Motives
