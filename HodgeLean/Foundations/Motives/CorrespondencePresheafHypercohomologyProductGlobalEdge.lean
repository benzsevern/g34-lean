module

public import HodgeLean.Foundations.Motives.CorrespondencePresheafHypercohomologyProduct
public import HodgeLean.Foundations.Motives.CorrespondencePresheafTensorGlobalEdge
public import HodgeLean.Foundations.Motives.CorrespondencePresheafSectionClassNaturality

@[expose] public section

/-! # Evaluation of actual hypercohomology multiplication on section classes
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint Opposite
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

/-- Actual hypercohomology multiplication takes section classes to the class of their actual complex product. -/
theorem presheafHypercohomologyProduct_globalEdge (X : Over (Spec ↧ℂ))
    {K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} (TopCat.of (ComplexPoint X))) ℕ}
    (R : NonnegativeInjectiveComplexResolution
      ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj K))
    [QuasiIso (HomologicalComplex.extendMap
      (additivePresheafTensorComparison (TopCat.of (ComplexPoint X)) K K R.complex R.complex R.ι R.ι)
        ComplexShape.embeddingUpNat)]
    (μ : additiveTensorPresheafComplex (TopCat.of (ComplexPoint X)) K K ⟶ K)
    (p q : ℕ) (a : (K.X p).obj (op ⊤)) (b : (K.X q).obj (op ⊤))
    (ha : (K.d p (p + 1)).app (op ⊤) a = 0)
    (hb : (K.d q (q + 1)).app (op ⊤) b = 0)
    (hμ : (K.d (p + q) (p + q + 1)).app (op ⊤)
      ((μ.f (p + q)).app (op ⊤)
        (additiveTensorPresheafGlobalSection _ K K p q a b)) = 0) :
    presheafHypercohomologyProduct X R μ p q
      (presheafSectionHypercohomologyClass X K p a ha)
      (presheafSectionHypercohomologyClass X K q b hb) =
    presheafSectionHypercohomologyClass X K (p + q)
      ((μ.f (p + q)).app (op ⊤)
        (additiveTensorPresheafGlobalSection _ K K p q a b)) hμ := by
  change hypercohomologyMap X (HomologicalComplex.extendMap
    ((additiveSheafificationComplexFunctor _).map μ) ComplexShape.embeddingUpNat)
      ((p + q : ℕ) : ℤ)
    (presheafResolutionHypercohomologyTensorProduct X R R p q
      (presheafSectionHypercohomologyClass X K p a ha)
      (presheafSectionHypercohomologyClass X K q b hb)) = _
  exact (congrArg (hypercohomologyMap X (HomologicalComplex.extendMap
    ((additiveSheafificationComplexFunctor _).map μ) ComplexShape.embeddingUpNat)
      ((p + q : ℕ) : ℤ))
    (presheafResolutionHypercohomologyTensorProduct_globalEdge X R R p q a b ha hb)).trans
      (presheafSectionHypercohomologyClass_naturality X μ (p + q)
        (additiveTensorPresheafGlobalSection _ K K p q a b)
        (additiveTensorPresheafGlobalSection_closed _ K K p q a b ha hb) hμ)

end HodgeLean.Foundations.Motives
