module

public import HodgeLean.Foundations.Motives.CorrespondencePresheafResolutionTensorEvaluation
public import HodgeLean.Foundations.Motives.CorrespondencePresheafResolutionTensorSquare
public import HodgeLean.Foundations.Motives.CorrespondenceResolutionTensorSourceNaturality

@[expose] public section

/-! # Naturality on the actual presheaf tensor source
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option backward.isDefEq.respectTransparency.types false

/-- The tensor operation on original presheaf tensor sources is natural in both source complexes. -/
theorem presheafResolutionHypercohomologyTensorProduct_naturality (X : Over (Spec ↧ℂ))
    {K L K' L' : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} (TopCat.of (ComplexPoint X))) ℕ}
    (R : NonnegativeInjectiveComplexResolution
      ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj K))
    (R' : NonnegativeInjectiveComplexResolution
      ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj K'))
    (S : NonnegativeInjectiveComplexResolution
      ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj L))
    (S' : NonnegativeInjectiveComplexResolution
      ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj L'))
    [QuasiIso (HomologicalComplex.extendMap
      (additivePresheafTensorComparison (TopCat.of (ComplexPoint X)) K L R.complex S.complex R.ι S.ι)
        ComplexShape.embeddingUpNat)]
    [QuasiIso (HomologicalComplex.extendMap
      (additivePresheafTensorComparison (TopCat.of (ComplexPoint X)) K' L' R'.complex S'.complex R'.ι S'.ι)
        ComplexShape.embeddingUpNat)]
    (u : K ⟶ K') (v : L ⟶ L') (p q : ℕ)
    (α : ℍ^(p : ℤ)(X; ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj K).extend
      ComplexShape.embeddingUpNat))
    (β : ℍ^(q : ℤ)(X; ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj L).extend
      ComplexShape.embeddingUpNat)) :
    hypercohomologyMap X (HomologicalComplex.extendMap
      ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).map
        (additiveTensorPresheafComplexMap (TopCat.of (ComplexPoint X)) u v))
          ComplexShape.embeddingUpNat) ((p + q : ℕ) : ℤ)
      (presheafResolutionHypercohomologyTensorProduct X R S p q α β) =
    presheafResolutionHypercohomologyTensorProduct X R' S' p q
      (hypercohomologyMap X (HomologicalComplex.extendMap
        ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).map u)
          ComplexShape.embeddingUpNat) (p : ℤ) α)
      (hypercohomologyMap X (HomologicalComplex.extendMap
        ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).map v)
          ComplexShape.embeddingUpNat) (q : ℤ) β) := by
  apply (hypercohomologyQuasiIsoLinearEquiv X (HomologicalComplex.extendMap
    (additivePresheafTensorComparison (TopCat.of (ComplexPoint X)) K' L' R'.complex S'.complex R'.ι S'.ι)
      ComplexShape.embeddingUpNat) ((p + q : ℕ) : ℤ)).injective
  exact (presheafResolutionTensorSource_hypercohomology X R R' S S' u v ((p + q : ℕ) : ℤ)
    (presheafResolutionHypercohomologyTensorProduct X R S p q α β)).symm.trans
      ((congrArg (hypercohomologyMap X (HomologicalComplex.extendMap
        (additiveSheafTensorComplexMap (TopCat.of (ComplexPoint X))
          (nonnegativeInjectiveComplexResolutionMap R R'
            ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).map u))
          (nonnegativeInjectiveComplexResolutionMap S S'
            ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).map v)))
          ComplexShape.embeddingUpNat) ((p + q : ℕ) : ℤ))
        (presheafResolutionHypercohomologyTensorProduct_comparison X R S p q α β)).trans
        ((resolutionHypercohomologyTensorProduct_source_naturality X R R' S S'
          ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).map u)
          ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).map v) p q α β).trans
          (presheafResolutionHypercohomologyTensorProduct_comparison X R' S' p q _ _).symm))

end HodgeLean.Foundations.Motives
