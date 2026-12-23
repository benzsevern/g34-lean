module

public import HodgeLean.Foundations.Motives.CorrespondencePresheafTensorComparison
public import HodgeLean.Foundations.Motives.CorrespondenceResolutionHypercohomologyTensorProduct
public import HodgeLean.Foundations.Motives.CorrespondenceHypercohomologyQuasiIsoLinearEquiv

@[expose] public section

/-! # Tensor classes on the actual presheaf tensor source
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- Recover the tensor class on the original sheafified presheaf tensor source by its comparison equivalence. -/
def presheafResolutionHypercohomologyTensorProduct (X : Over (Spec ↧ℂ))
    {K L : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} (TopCat.of (ComplexPoint X))) ℕ}
    (R : NonnegativeInjectiveComplexResolution
      ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj K))
    (S : NonnegativeInjectiveComplexResolution
      ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj L))
    [QuasiIso (HomologicalComplex.extendMap
      (additivePresheafTensorComparison (TopCat.of (ComplexPoint X)) K L R.complex S.complex R.ι S.ι)
        ComplexShape.embeddingUpNat)] (p q : ℕ) :
    ℍ^(p : ℤ)(X; ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj K).extend
      ComplexShape.embeddingUpNat) →ₗ[ℤ]
    ℍ^(q : ℤ)(X; ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj L).extend
      ComplexShape.embeddingUpNat) →ₗ[ℤ]
    ℍ^((p + q : ℕ) : ℤ)(X;
      ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj
        (additiveTensorPresheafComplex (TopCat.of (ComplexPoint X)) K L)).extend
          ComplexShape.embeddingUpNat) :=
  (resolutionHypercohomologyTensorProduct X R S p q).compr₂
    (hypercohomologyQuasiIsoLinearEquiv X
      (HomologicalComplex.extendMap
        (additivePresheafTensorComparison (TopCat.of (ComplexPoint X)) K L R.complex S.complex R.ι S.ι)
          ComplexShape.embeddingUpNat) ((p + q : ℕ) : ℤ)).symm.toLinearMap

end HodgeLean.Foundations.Motives
