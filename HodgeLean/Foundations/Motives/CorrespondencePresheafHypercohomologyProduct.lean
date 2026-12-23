module

public import HodgeLean.Foundations.Motives.CorrespondencePresheafResolutionTensorProduct

@[expose] public section

/-! # Hypercohomology multiplication from an actual presheaf complex product
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- Apply an actual presheaf complex multiplication to the tensor class recovered on its original source. -/
def presheafHypercohomologyProduct (X : Over (Spec ↧ℂ))
    {K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} (TopCat.of (ComplexPoint X))) ℕ}
    (R : NonnegativeInjectiveComplexResolution
      ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj K))
    [QuasiIso (HomologicalComplex.extendMap
      (additivePresheafTensorComparison (TopCat.of (ComplexPoint X)) K K R.complex R.complex R.ι R.ι)
        ComplexShape.embeddingUpNat)]
    (μ : additiveTensorPresheafComplex (TopCat.of (ComplexPoint X)) K K ⟶ K) (p q : ℕ) :
    ℍ^(p : ℤ)(X; ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj K).extend
      ComplexShape.embeddingUpNat) →ₗ[ℤ]
    ℍ^(q : ℤ)(X; ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj K).extend
      ComplexShape.embeddingUpNat) →ₗ[ℤ]
    ℍ^((p + q : ℕ) : ℤ)(X; ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj K).extend
      ComplexShape.embeddingUpNat) :=
  (presheafResolutionHypercohomologyTensorProduct X R R p q).compr₂
    (hypercohomologyMap X (HomologicalComplex.extendMap
      ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).map μ)
        ComplexShape.embeddingUpNat) ((p + q : ℕ) : ℤ)).toIntLinearMap

end HodgeLean.Foundations.Motives
