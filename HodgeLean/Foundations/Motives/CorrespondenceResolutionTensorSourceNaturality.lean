module

public import HodgeLean.Foundations.Motives.CorrespondenceResolutionHypercohomologyTensorProduct
public import HodgeLean.Foundations.Motives.CorrespondenceInjectiveResolutionMapHypercohomology
public import HodgeLean.Foundations.Motives.CorrespondenceInjectiveHypercohomologyTensorNaturality

@[expose] public section

/-! # Tensor naturality for maps of resolved source complexes
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option backward.isDefEq.respectTransparency.types false

/-- Tensor classes follow arbitrary source maps through their actual lifted resolution maps. -/
theorem resolutionHypercohomologyTensorProduct_source_naturality (X : Over (Spec ↧ℂ))
    {K L K' L' : CochainComplex (AnalyticAdditiveSheaf X) ℕ}
    (R : NonnegativeInjectiveComplexResolution K) (R' : NonnegativeInjectiveComplexResolution K')
    (S : NonnegativeInjectiveComplexResolution L) (S' : NonnegativeInjectiveComplexResolution L')
    (f : K ⟶ K') (g : L ⟶ L') (p q : ℕ)
    (α : ℍ^(p : ℤ)(X; K.extend ComplexShape.embeddingUpNat))
    (β : ℍ^(q : ℤ)(X; L.extend ComplexShape.embeddingUpNat)) :
    hypercohomologyMap X
      (HomologicalComplex.extendMap
        (additiveSheafTensorComplexMap (TopCat.of (ComplexPoint X))
          (nonnegativeInjectiveComplexResolutionMap R R' f)
          (nonnegativeInjectiveComplexResolutionMap S S' g)) ComplexShape.embeddingUpNat)
        ((p + q : ℕ) : ℤ) (resolutionHypercohomologyTensorProduct X R S p q α β) =
    resolutionHypercohomologyTensorProduct X R' S' p q
      (hypercohomologyMap X (HomologicalComplex.extendMap f ComplexShape.embeddingUpNat) (p : ℤ) α)
      (hypercohomologyMap X (HomologicalComplex.extendMap g ComplexShape.embeddingUpNat) (q : ℤ) β) := by
  letI := R.injective
  letI := R'.injective
  letI := S.injective
  letI := S'.injective
  exact (injectiveHypercohomologyTensorProduct_naturality X
    (nonnegativeInjectiveComplexResolutionMap R R' f)
    (nonnegativeInjectiveComplexResolutionMap S S' g) p q
    (hypercohomologyMap X (HomologicalComplex.extendMap R.ι ComplexShape.embeddingUpNat) (p : ℤ) α)
    (hypercohomologyMap X (HomologicalComplex.extendMap S.ι ComplexShape.embeddingUpNat) (q : ℤ) β)).trans
      (congrArg₂ (fun x y => injectiveHypercohomologyTensorProduct X R'.complex S'.complex p q x y)
        (nonnegativeInjectiveComplexResolutionMap_hypercohomology X R R' f (p : ℤ) α)
        (nonnegativeInjectiveComplexResolutionMap_hypercohomology X S S' g (q : ℤ) β))

end HodgeLean.Foundations.Motives
