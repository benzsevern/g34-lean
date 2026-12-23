module

public import HodgeLean.Foundations.Motives.CorrespondencePresheafHypercohomologyProduct
public import HodgeLean.Foundations.Motives.CorrespondencePresheafResolutionTensorNaturality

@[expose] public section

/-! # Multiplicative source maps on actual hypercohomology products
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option backward.isDefEq.respectTransparency.types false

/-- A multiplicative map of the actual source complexes induces a multiplicative map on their constructed hypercohomology products. -/
theorem presheafHypercohomologyProduct_naturality (X : Over (Spec ↧ℂ))
    {K L : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} (TopCat.of (ComplexPoint X))) ℕ}
    (R : NonnegativeInjectiveComplexResolution
      ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj K))
    (S : NonnegativeInjectiveComplexResolution
      ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj L))
    [QuasiIso (HomologicalComplex.extendMap
      (additivePresheafTensorComparison (TopCat.of (ComplexPoint X)) K K R.complex R.complex R.ι R.ι)
        ComplexShape.embeddingUpNat)]
    [QuasiIso (HomologicalComplex.extendMap
      (additivePresheafTensorComparison (TopCat.of (ComplexPoint X)) L L S.complex S.complex S.ι S.ι)
        ComplexShape.embeddingUpNat)]
    (μ : additiveTensorPresheafComplex (TopCat.of (ComplexPoint X)) K K ⟶ K)
    (ν : additiveTensorPresheafComplex (TopCat.of (ComplexPoint X)) L L ⟶ L)
    (f : K ⟶ L)
    (hf : additiveTensorPresheafComplexMap (TopCat.of (ComplexPoint X)) f f ≫ ν = μ ≫ f)
    (p q : ℕ)
    (α : ℍ^(p : ℤ)(X; ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj K).extend
      ComplexShape.embeddingUpNat))
    (β : ℍ^(q : ℤ)(X; ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj K).extend
      ComplexShape.embeddingUpNat)) :
    hypercohomologyMap X (HomologicalComplex.extendMap
      ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).map f)
        ComplexShape.embeddingUpNat) ((p + q : ℕ) : ℤ)
      (presheafHypercohomologyProduct X R μ p q α β) =
    presheafHypercohomologyProduct X S ν p q
      (hypercohomologyMap X (HomologicalComplex.extendMap
        ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).map f)
          ComplexShape.embeddingUpNat) (p : ℤ) α)
      (hypercohomologyMap X (HomologicalComplex.extendMap
        ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).map f)
          ComplexShape.embeddingUpNat) (q : ℤ) β) := by
  let T := additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))
  change hypercohomologyMap X (HomologicalComplex.extendMap (T.map f) ComplexShape.embeddingUpNat)
      ((p + q : ℕ) : ℤ)
      (hypercohomologyMap X (HomologicalComplex.extendMap (T.map μ) ComplexShape.embeddingUpNat)
        ((p + q : ℕ) : ℤ) (presheafResolutionHypercohomologyTensorProduct X R R p q α β)) =
    hypercohomologyMap X (HomologicalComplex.extendMap (T.map ν) ComplexShape.embeddingUpNat)
      ((p + q : ℕ) : ℤ) (presheafResolutionHypercohomologyTensorProduct X S S p q
        (hypercohomologyMap X (HomologicalComplex.extendMap (T.map f) ComplexShape.embeddingUpNat) (p : ℤ) α)
        (hypercohomologyMap X (HomologicalComplex.extendMap (T.map f) ComplexShape.embeddingUpNat) (q : ℤ) β))
  rw [← presheafResolutionHypercohomologyTensorProduct_naturality X R S R S f f p q α β]
  let a := presheafResolutionHypercohomologyTensorProduct X R R p q α β
  let fm := HomologicalComplex.extendMap (T.map μ) ComplexShape.embeddingUpNat
  let ff := HomologicalComplex.extendMap (T.map f) ComplexShape.embeddingUpNat
  let ft := HomologicalComplex.extendMap
    (T.map (additiveTensorPresheafComplexMap (TopCat.of (ComplexPoint X)) f f)) ComplexShape.embeddingUpNat
  let fn := HomologicalComplex.extendMap (T.map ν) ComplexShape.embeddingUpNat
  have hc : fm ≫ ff = ft ≫ fn := by
    dsimp only [fm, ff, ft, fn]
    rw [← HomologicalComplex.extendMap_comp, ← HomologicalComplex.extendMap_comp,
      ← T.map_comp, ← T.map_comp, hf]
  exact (hypercohomologyMap_comp_apply X fm ff ((p + q : ℕ) : ℤ) a).symm.trans
    ((congrArg (fun u => hypercohomologyMap X u ((p + q : ℕ) : ℤ) a) hc).trans
      (hypercohomologyMap_comp_apply X ft fn ((p + q : ℕ) : ℤ) a))

end HodgeLean.Foundations.Motives
