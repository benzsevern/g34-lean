module

public import HodgeLean.Foundations.Motives.CorrespondenceRationalConstantPresheafDeRhamFactor
public import HodgeLean.Foundations.Motives.CorrespondenceConstantCoefficientHypercohomologyProduct
public import HodgeLean.Foundations.Motives.CorrespondenceHolomorphicAugmentationHypercohomologyProduct
public import HodgeLean.Foundations.Motives.CorrespondenceHolomorphicFullSourceProductComparison

@[expose] public section

/-! # Multiplicativity of the actual rational source map to de Rham cohomology
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual rational source map preserves multiplication into the filtered holomorphic product. -/
theorem rationalConstantPresheafToDeRham_product (X : Over (Spec ↧ℂ))
    [IsIntegral X.left] [Smooth X.hom]
    (A : NonnegativeInjectiveComplexResolution
      ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj
        (constantAdditivePresheafComplex (TopCat.of (ComplexPoint X)) (AddCommGrpCat.of ℚ))))
    (B : NonnegativeInjectiveComplexResolution
      ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj
        (constantAdditivePresheafComplex (TopCat.of (ComplexPoint X)) (AddCommGrpCat.of ℂ))))
    (C : NonnegativeInjectiveComplexResolution
      ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj
        (holomorphicDeRhamPresheafComplex X (dim X.left))))
    (p q : ℕ)
    (α : ℍ^(p : ℤ)(X; ((additiveSheafificationComplexFunctor _).obj
      (constantAdditivePresheafComplex (TopCat.of (ComplexPoint X)) (AddCommGrpCat.of ℚ))).extend
        ComplexShape.embeddingUpNat))
    (β : ℍ^(q : ℤ)(X; ((additiveSheafificationComplexFunctor _).obj
      (constantAdditivePresheafComplex (TopCat.of (ComplexPoint X)) (AddCommGrpCat.of ℚ))).extend
        ComplexShape.embeddingUpNat)) :
    letI := constantPresheafResolutionTensorComparison_quasiIso ℚ (TopCat.of (ComplexPoint X)) A A
    hypercohomologyMap X (rationalConstantPresheafToDeRhamComplexInt X) ((p + q : ℕ) : ℤ)
      (presheafHypercohomologyProduct X A (constantPresheafComplexProduct ℚ _) p q α β) =
    holomorphicHypercohomologyProduct X p q
      (hypercohomologyMap X (rationalConstantPresheafToDeRhamComplexInt X) (p : ℤ) α)
      (hypercohomologyMap X (rationalConstantPresheafToDeRhamComplexInt X) (q : ℤ) β) := by
  let Y := TopCat.of (ComplexPoint X)
  let S := additiveSheafificationComplexFunctor Y
  let c := HomologicalComplex.extendMap (S.map (constantAdditivePresheafComplexMap (algebraMap ℚ ℂ) Y))
    ComplexShape.embeddingUpNat
  let g := HomologicalComplex.extendMap (S.map (constantsToHolomorphicDeRhamPresheafComplex X (dim X.left)))
    ComplexShape.embeddingUpNat
  let e := HomologicalComplex.extendMap (holomorphicDeRhamSheafificationIso X (dim X.left)).hom
    ComplexShape.embeddingUpNat
  letI := constantPresheafResolutionTensorComparison_quasiIso ℚ Y A A
  letI := constantPresheafResolutionTensorComparison_quasiIso ℂ Y B B
  letI := holomorphicPresheafResolutionTensorComparison_quasiIso X (dim X.left) C C
  have hF (n : ℕ)
      (γ : ℍ^(n : ℤ)(X; (S.obj (constantAdditivePresheafComplex Y (AddCommGrpCat.of ℚ))).extend
        ComplexShape.embeddingUpNat)) :
      hypercohomologyMap X (rationalConstantPresheafToDeRhamComplexInt X) (n : ℤ) γ =
      hypercohomologyMap X e (n : ℤ)
        (hypercohomologyMap X g (n : ℤ) (hypercohomologyMap X c (n : ℤ) γ)) :=
    (congrArg (fun f => hypercohomologyMap X f (n : ℤ) γ)
      (rationalConstantPresheafToDeRhamComplexInt_factor X)).trans
      ((hypercohomologyMap_comp_apply X (c ≫ g) e (n : ℤ) γ).trans
        (congrArg (hypercohomologyMap X e (n : ℤ))
          (hypercohomologyMap_comp_apply X c g (n : ℤ) γ)))
  let a := hypercohomologyMap X c (p : ℤ) α
  let b := hypercohomologyMap X c (q : ℤ) β
  have hc := constantAdditivePresheafComplexMap_hypercohomology_product X ℚ ℂ (algebraMap ℚ ℂ) A B p q α β
  have hg := constantsToHolomorphicDeRhamPresheafComplex_hypercohomology_product X (dim X.left) B C p q a b
  have he := holomorphicFullSourceProduct_comparison X C p q
    (hypercohomologyMap X g (p : ℤ) a) (hypercohomologyMap X g (q : ℤ) b)
  exact (hF (p + q) (presheafHypercohomologyProduct X A (constantPresheafComplexProduct ℚ Y) p q α β)).trans
    ((congrArg (fun v => hypercohomologyMap X e ((p + q : ℕ) : ℤ)
      (hypercohomologyMap X g ((p + q : ℕ) : ℤ) v)) hc).trans
      ((congrArg (hypercohomologyMap X e ((p + q : ℕ) : ℤ)) hg).trans
        (he.trans (congrArg₂ (fun x y => holomorphicHypercohomologyProduct X p q x y)
          (hF p α).symm (hF q β).symm))))

end HodgeLean.Foundations.Motives
