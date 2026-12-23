module

public import HodgeLean.Foundations.Motives.CorrespondencePresheafHypercohomologyProductNaturality
public import HodgeLean.Foundations.Motives.CorrespondenceConstantTensorComparisonQuasiIso
public import HodgeLean.Foundations.Motives.CorrespondenceConstantCoefficientComplexProduct

@[expose] public section

/-! # Multiplicativity of actual constant coefficient maps on hypercohomology
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option backward.isDefEq.respectTransparency.types false

/-- Actual coefficient maps preserve the constructed products on constant-source hypercohomology. -/
theorem constantAdditivePresheafComplexMap_hypercohomology_product
    (X : Over (Spec ↧ℂ)) (R S : Type) [Field R] [CharZero R] [Field S] [CharZero S] (φ : R →+* S)
    (A : NonnegativeInjectiveComplexResolution
      ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj
        (constantAdditivePresheafComplex (TopCat.of (ComplexPoint X)) (AddCommGrpCat.of R))))
    (B : NonnegativeInjectiveComplexResolution
      ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj
        (constantAdditivePresheafComplex (TopCat.of (ComplexPoint X)) (AddCommGrpCat.of S))))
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
    letI := constantPresheafResolutionTensorComparison_quasiIso S (TopCat.of (ComplexPoint X)) B B
    hypercohomologyMap X (HomologicalComplex.extendMap
      ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).map
        (constantAdditivePresheafComplexMap φ (TopCat.of (ComplexPoint X))))
      ComplexShape.embeddingUpNat) ((p + q : ℕ) : ℤ)
      (presheafHypercohomologyProduct X A (constantPresheafComplexProduct R (TopCat.of (ComplexPoint X))) p q α β) =
    presheafHypercohomologyProduct X B (constantPresheafComplexProduct S (TopCat.of (ComplexPoint X))) p q
      (hypercohomologyMap X (HomologicalComplex.extendMap
        ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).map
          (constantAdditivePresheafComplexMap φ (TopCat.of (ComplexPoint X))))
        ComplexShape.embeddingUpNat) (p : ℤ) α)
      (hypercohomologyMap X (HomologicalComplex.extendMap
        ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).map
          (constantAdditivePresheafComplexMap φ (TopCat.of (ComplexPoint X))))
        ComplexShape.embeddingUpNat) (q : ℤ) β) := by
  letI := constantPresheafResolutionTensorComparison_quasiIso R (TopCat.of (ComplexPoint X)) A A
  letI := constantPresheafResolutionTensorComparison_quasiIso S (TopCat.of (ComplexPoint X)) B B
  exact presheafHypercohomologyProduct_naturality X A B
    (constantPresheafComplexProduct R (TopCat.of (ComplexPoint X)))
    (constantPresheafComplexProduct S (TopCat.of (ComplexPoint X)))
    (constantAdditivePresheafComplexMap φ (TopCat.of (ComplexPoint X)))
    (constantAdditivePresheafComplexMap_product φ (TopCat.of (ComplexPoint X))) p q α β

end HodgeLean.Foundations.Motives
