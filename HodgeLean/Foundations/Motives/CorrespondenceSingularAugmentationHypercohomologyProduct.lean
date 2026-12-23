module

public import HodgeLean.Foundations.Motives.CorrespondencePresheafHypercohomologyProductNaturality
public import HodgeLean.Foundations.Motives.CorrespondenceConstantTensorComparisonQuasiIso
public import HodgeLean.Foundations.Motives.CorrespondenceSingularResolutionTensorQuasiIso
public import HodgeLean.Foundations.Motives.CorrespondenceSingularAugmentationProduct

@[expose] public section

/-! # Multiplicativity of the actual singular augmentation on hypercohomology
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual singular constant augmentation preserves the constructed products on source hypercohomology. -/
theorem constantsToSingularCochainPresheafComplex_hypercohomology_product
    (X : Over (Spec ↧ℂ)) (R : Type) [Field R] [CharZero R]
    (A : NonnegativeInjectiveComplexResolution
      ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj
        (constantAdditivePresheafComplex (TopCat.of (ComplexPoint X)) (AddCommGrpCat.of R))))
    (B : NonnegativeInjectiveComplexResolution
      (AlgebraicTopology.Singular.singularCochainSheafComplex R (TopCat.of (ComplexPoint X))))
    (p q : ℕ)
    (α : ℍ^(p : ℤ)(X;
      ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj
        (constantAdditivePresheafComplex (TopCat.of (ComplexPoint X)) (AddCommGrpCat.of R))).extend
          ComplexShape.embeddingUpNat))
    (β : ℍ^(q : ℤ)(X;
      ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj
        (constantAdditivePresheafComplex (TopCat.of (ComplexPoint X)) (AddCommGrpCat.of R))).extend
          ComplexShape.embeddingUpNat)) :
    letI := constantPresheafResolutionTensorComparison_quasiIso R (TopCat.of (ComplexPoint X)) A A
    letI := singularPresheafResolutionTensorComparison_quasiIso R (TopCat.of (ComplexPoint X)) B B
    hypercohomologyMap X (HomologicalComplex.extendMap
      ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).map
        (constantsToSingularCochainPresheafComplex R (TopCat.of (ComplexPoint X))))
      ComplexShape.embeddingUpNat) ((p + q : ℕ) : ℤ)
      (presheafHypercohomologyProduct X A (constantPresheafComplexProduct R (TopCat.of (ComplexPoint X))) p q α β) =
    presheafHypercohomologyProduct X B (singularCochainPresheafComplexProduct R (TopCat.of (ComplexPoint X))) p q
      (hypercohomologyMap X (HomologicalComplex.extendMap
        ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).map
          (constantsToSingularCochainPresheafComplex R (TopCat.of (ComplexPoint X))))
        ComplexShape.embeddingUpNat) (p : ℤ) α)
      (hypercohomologyMap X (HomologicalComplex.extendMap
        ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).map
          (constantsToSingularCochainPresheafComplex R (TopCat.of (ComplexPoint X))))
        ComplexShape.embeddingUpNat) (q : ℤ) β) := by
  letI := constantPresheafResolutionTensorComparison_quasiIso R (TopCat.of (ComplexPoint X)) A A
  letI := singularPresheafResolutionTensorComparison_quasiIso R (TopCat.of (ComplexPoint X)) B B
  exact presheafHypercohomologyProduct_naturality X A B
    (constantPresheafComplexProduct R (TopCat.of (ComplexPoint X)))
    (singularCochainPresheafComplexProduct R (TopCat.of (ComplexPoint X)))
    (constantsToSingularCochainPresheafComplex R (TopCat.of (ComplexPoint X)))
    (constantsToSingularCochainPresheafComplex_product R (TopCat.of (ComplexPoint X))) p q α β

end HodgeLean.Foundations.Motives
