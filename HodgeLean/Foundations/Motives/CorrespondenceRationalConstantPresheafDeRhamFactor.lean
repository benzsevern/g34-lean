module

public import HodgeLean.Foundations.Motives.CorrespondenceRationalConstantPresheafToDeRham
public import HodgeLean.Foundations.Motives.CorrespondenceConstantPresheafRationalCoefficientInt
public import HodgeLean.Foundations.Motives.CorrespondenceConstantPresheafHolomorphicAugmentationInt

@[expose] public section

/-! # Actual factorization of the rational constant-presheaf de Rham map
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- The retained rational map to forms factors through the actual coefficient map and holomorphic augmentation. -/
theorem rationalConstantPresheafToDeRhamComplexInt_factor (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom] :
    rationalConstantPresheafToDeRhamComplexInt X =
      (HomologicalComplex.extendMap
        ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).map
          (constantAdditivePresheafComplexMap (algebraMap ℚ ℂ) (TopCat.of (ComplexPoint X))))
          ComplexShape.embeddingUpNat ≫
       HomologicalComplex.extendMap
        ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).map
          (constantsToHolomorphicDeRhamPresheafComplex X (dim X.left))) ComplexShape.embeddingUpNat) ≫
       HomologicalComplex.extendMap (holomorphicDeRhamSheafificationIso X (dim X.left)).hom
         ComplexShape.embeddingUpNat := by
  symm
  rw [Category.assoc, constantPresheafSheafComplexIsoInt_holomorphicAugmentation,
    ← Category.assoc, constantPresheafSheafComplexIsoInt_rationalCoefficient, Category.assoc]
  rfl

end HodgeLean.Foundations.Motives
