module

public import HodgeLean.Foundations.Motives.CorrespondenceInjectiveGlobalCohomologyEquiv
public import HodgeLean.Foundations.Motives.CorrespondenceSheafGlobalCohomologyTensorProduct

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- Tensor global cohomology classes through the actual edge equivalences of K-injective factors. -/
def injectiveHypercohomologyTensorProduct (X : Over (Spec ↧ℂ))
    (I J : CochainComplex (AnalyticAdditiveSheaf X) ℕ)
    [CochainComplex.IsKInjective (I.extend ComplexShape.embeddingUpNat)]
    [CochainComplex.IsKInjective (J.extend ComplexShape.embeddingUpNat)] (p q : ℕ) :
    ℍ^(p : ℤ)(X; I.extend ComplexShape.embeddingUpNat) →ₗ[ℤ]
    ℍ^(q : ℤ)(X; J.extend ComplexShape.embeddingUpNat) →ₗ[ℤ]
    ℍ^((p + q : ℕ) : ℤ)(X;
      (additiveSheafTensorComplex (TopCat.of (ComplexPoint X)) I J).extend
        ComplexShape.embeddingUpNat) :=
  ((additiveSheafGlobalCohomologyTensorProduct (TopCat.of (ComplexPoint X)) I J p q).compl₁₂
    (injectiveGlobalCohomologyHypercohomologyEquiv X
      (I.extend ComplexShape.embeddingUpNat) (p : ℤ)).symm.toLinearMap
    (injectiveGlobalCohomologyHypercohomologyEquiv X
      (J.extend ComplexShape.embeddingUpNat) (q : ℤ)).symm.toLinearMap).compr₂
    (globalSectionsToHypercohomology X
      ((additiveSheafTensorComplex (TopCat.of (ComplexPoint X)) I J).extend
        ComplexShape.embeddingUpNat) ((p + q : ℕ) : ℤ)).toIntLinearMap

end HodgeLean.Foundations.Motives
