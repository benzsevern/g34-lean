module

public import HodgeLean.Foundations.Motives.CorrespondenceInjectiveResolutionComparison
public import HodgeLean.Foundations.Motives.CorrespondenceInjectiveHypercohomologyTensorProduct

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- The actual bilinear hypercohomology tensor operation through any specified injective replacements. -/
def resolutionHypercohomologyTensorProduct (X : Over (Spec ↧ℂ))
    {K L : CochainComplex (AnalyticAdditiveSheaf X) ℕ}
    (R : NonnegativeInjectiveComplexResolution K) (S : NonnegativeInjectiveComplexResolution L)
    (p q : ℕ) :
    ℍ^(p : ℤ)(X; K.extend ComplexShape.embeddingUpNat) →ₗ[ℤ]
    ℍ^(q : ℤ)(X; L.extend ComplexShape.embeddingUpNat) →ₗ[ℤ]
    ℍ^((p + q : ℕ) : ℤ)(X;
      (additiveSheafTensorComplex (TopCat.of (ComplexPoint X)) R.complex S.complex).extend
        ComplexShape.embeddingUpNat) := by
  letI := R.injective
  letI := S.injective
  exact (injectiveHypercohomologyTensorProduct X R.complex S.complex p q).compl₁₂
    (hypercohomologyMap X (HomologicalComplex.extendMap R.ι ComplexShape.embeddingUpNat)
      (p : ℤ)).toIntLinearMap
    (hypercohomologyMap X (HomologicalComplex.extendMap S.ι ComplexShape.embeddingUpNat)
      (q : ℤ)).toIntLinearMap

end HodgeLean.Foundations.Motives
