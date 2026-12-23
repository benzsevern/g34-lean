module

public import HodgeLean.Foundations.Motives.CorrespondencePresheafHypercohomologyProductNaturality
public import HodgeLean.Foundations.Motives.CorrespondenceConstantTensorComparisonQuasiIso
public import HodgeLean.Foundations.Motives.CorrespondenceHolomorphicResolutionTensorQuasiIso
public import HodgeLean.Foundations.Motives.CorrespondenceHolomorphicAugmentationProduct

@[expose] public section

/-! # Multiplicativity of the actual holomorphic augmentation on hypercohomology
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual holomorphic constant augmentation preserves the constructed products on source hypercohomology. -/
theorem constantsToHolomorphicDeRhamPresheafComplex_hypercohomology_product
    (X : Over (Spec ↧ℂ)) (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    (A : NonnegativeInjectiveComplexResolution
      ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj
        (constantAdditivePresheafComplex (TopCat.of (ComplexPoint X)) (AddCommGrpCat.of ℂ))))
    (B : NonnegativeInjectiveComplexResolution
      ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj
        (holomorphicDeRhamPresheafComplex X d)))
    (p q : ℕ)
    (α : ℍ^(p : ℤ)(X;
      ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj
        (constantAdditivePresheafComplex (TopCat.of (ComplexPoint X)) (AddCommGrpCat.of ℂ))).extend
          ComplexShape.embeddingUpNat))
    (β : ℍ^(q : ℤ)(X;
      ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj
        (constantAdditivePresheafComplex (TopCat.of (ComplexPoint X)) (AddCommGrpCat.of ℂ))).extend
          ComplexShape.embeddingUpNat)) :
    letI := constantPresheafResolutionTensorComparison_quasiIso ℂ (TopCat.of (ComplexPoint X)) A A
    letI := holomorphicPresheafResolutionTensorComparison_quasiIso X d B B
    hypercohomologyMap X (HomologicalComplex.extendMap
      ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).map
        (constantsToHolomorphicDeRhamPresheafComplex X d))
      ComplexShape.embeddingUpNat) ((p + q : ℕ) : ℤ)
      (presheafHypercohomologyProduct X A (constantPresheafComplexProduct ℂ (TopCat.of (ComplexPoint X))) p q α β) =
    presheafHypercohomologyProduct X B (holomorphicDeRhamPresheafComplexProduct X d) p q
      (hypercohomologyMap X (HomologicalComplex.extendMap
        ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).map
          (constantsToHolomorphicDeRhamPresheafComplex X d))
        ComplexShape.embeddingUpNat) (p : ℤ) α)
      (hypercohomologyMap X (HomologicalComplex.extendMap
        ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).map
          (constantsToHolomorphicDeRhamPresheafComplex X d))
        ComplexShape.embeddingUpNat) (q : ℤ) β) := by
  letI := constantPresheafResolutionTensorComparison_quasiIso ℂ (TopCat.of (ComplexPoint X)) A A
  letI := holomorphicPresheafResolutionTensorComparison_quasiIso X d B B
  exact presheafHypercohomologyProduct_naturality X A B
    (constantPresheafComplexProduct ℂ (TopCat.of (ComplexPoint X)))
    (holomorphicDeRhamPresheafComplexProduct X d)
    (constantsToHolomorphicDeRhamPresheafComplex X d)
    (constantsToHolomorphicDeRhamPresheafComplex_product X d) p q α β

end HodgeLean.Foundations.Motives
