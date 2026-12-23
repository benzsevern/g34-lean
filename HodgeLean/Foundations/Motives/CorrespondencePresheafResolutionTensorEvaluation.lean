module

public import HodgeLean.Foundations.Motives.CorrespondencePresheafResolutionTensorProduct

@[expose] public section

/-! # Evaluation of tensor classes under the actual comparison
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- The actual source tensor class has the prescribed resolution tensor class as its comparison image. -/
theorem presheafResolutionHypercohomologyTensorProduct_comparison (X : Over (Spec ↧ℂ))
    {K L : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} (TopCat.of (ComplexPoint X))) ℕ}
    (R : NonnegativeInjectiveComplexResolution
      ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj K))
    (S : NonnegativeInjectiveComplexResolution
      ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj L))
    [QuasiIso (HomologicalComplex.extendMap
      (additivePresheafTensorComparison (TopCat.of (ComplexPoint X)) K L R.complex S.complex R.ι S.ι)
        ComplexShape.embeddingUpNat)] (p q : ℕ)
    (α : ℍ^(p : ℤ)(X; ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj K).extend
      ComplexShape.embeddingUpNat))
    (β : ℍ^(q : ℤ)(X; ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj L).extend
      ComplexShape.embeddingUpNat)) :
    hypercohomologyMap X (HomologicalComplex.extendMap
      (additivePresheafTensorComparison (TopCat.of (ComplexPoint X)) K L R.complex S.complex R.ι S.ι)
        ComplexShape.embeddingUpNat) ((p + q : ℕ) : ℤ)
      (presheafResolutionHypercohomologyTensorProduct X R S p q α β) =
      resolutionHypercohomologyTensorProduct X R S p q α β :=
  (hypercohomologyQuasiIsoLinearEquiv X (HomologicalComplex.extendMap
    (additivePresheafTensorComparison (TopCat.of (ComplexPoint X)) K L R.complex S.complex R.ι S.ι)
      ComplexShape.embeddingUpNat) ((p + q : ℕ) : ℤ)).apply_symm_apply _

end HodgeLean.Foundations.Motives
