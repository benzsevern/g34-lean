module

public import HodgeLean.Foundations.Motives.CorrespondencePresheafTensorGlobalCohomologyComparison
public import HodgeLean.Foundations.Motives.CorrespondencePresheafResolutionTensorEvaluation
public import HodgeLean.Foundations.Motives.CorrespondenceInjectiveHypercohomologyTensorEdge
public import HodgeLean.Foundations.Motives.CorrespondenceSheafGlobalCohomologyTensorEvaluation
public import HodgeLean.Foundations.Motives.CorrespondenceSheafTensorCycleHomologyEvaluation
public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveHomologyMapCycleClass

@[expose] public section

/-! # The actual source tensor operation on closed presheaf sections
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint TopologicalSpace Opposite
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The recovered source tensor operation takes classes of closed sections to their actual tensor class. -/
theorem presheafResolutionHypercohomologyTensorProduct_globalEdge (X : Over (Spec ↧ℂ))
    {K L : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} (TopCat.of (ComplexPoint X))) ℕ}
    (R : NonnegativeInjectiveComplexResolution
      ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj K))
    (S : NonnegativeInjectiveComplexResolution
      ((additiveSheafificationComplexFunctor (TopCat.of (ComplexPoint X))).obj L))
    [QuasiIso (HomologicalComplex.extendMap
      (additivePresheafTensorComparison (TopCat.of (ComplexPoint X)) K L R.complex S.complex R.ι S.ι)
        ComplexShape.embeddingUpNat)]
    (p q : ℕ) (a : (K.X p).obj (op ⊤)) (b : (L.X q).obj (op ⊤))
    (ha : (K.d p (p + 1)).app (op ⊤) a = 0)
    (hb : (L.d q (q + 1)).app (op ⊤) b = 0) :
    presheafResolutionHypercohomologyTensorProduct X R S p q
      (globalSectionsToHypercohomology X _ (p : ℤ)
        ((TopCat.Sheaf.globalSectionsComplexInt _
          (((additiveSheafificationComplexFunctor _).obj K).extend ComplexShape.embeddingUpNat)).homologyπ
            (p : ℤ) (presheafSheafifiedGlobalCycle _ K p a ha)))
      (globalSectionsToHypercohomology X _ (q : ℤ)
        ((TopCat.Sheaf.globalSectionsComplexInt _
          (((additiveSheafificationComplexFunctor _).obj L).extend ComplexShape.embeddingUpNat)).homologyπ
            (q : ℤ) (presheafSheafifiedGlobalCycle _ L q b hb))) =
    globalSectionsToHypercohomology X _ ((p + q : ℕ) : ℤ)
      ((TopCat.Sheaf.globalSectionsComplexInt _
        (((additiveSheafificationComplexFunctor _).obj
          (additiveTensorPresheafComplex _ K L)).extend ComplexShape.embeddingUpNat)).homologyπ
            ((p + q : ℕ) : ℤ)
          (presheafSheafifiedGlobalCycle _ (additiveTensorPresheafComplex _ K L) (p + q)
            (additiveTensorPresheafGlobalSection _ K L p q a b)
            (additiveTensorPresheafGlobalSection_closed _ K L p q a b ha hb))) := by
  let Y := TopCat.of (ComplexPoint X)
  let z := presheafSheafifiedGlobalCycle Y K p a ha
  let w := presheafSheafifiedGlobalCycle Y L q b hb
  let A := TopCat.Sheaf.globalSectionsComplexInt Y
    (((additiveSheafificationComplexFunctor Y).obj K).extend ComplexShape.embeddingUpNat)
  let B := TopCat.Sheaf.globalSectionsComplexInt Y
    (((additiveSheafificationComplexFunctor Y).obj L).extend ComplexShape.embeddingUpNat)
  let c := additivePresheafTensorComparison Y K L R.complex S.complex R.ι S.ι
  apply (hypercohomologyQuasiIsoLinearEquiv X
    (HomologicalComplex.extendMap c ComplexShape.embeddingUpNat) ((p + q : ℕ) : ℤ)).injective
  change hypercohomologyMap X (HomologicalComplex.extendMap c ComplexShape.embeddingUpNat)
    ((p + q : ℕ) : ℤ) _ = _
  rw [presheafResolutionHypercohomologyTensorProduct_comparison]
  letI := R.injective
  letI := S.injective
  change injectiveHypercohomologyTensorProduct X R.complex S.complex p q
    (hypercohomologyMap X (HomologicalComplex.extendMap R.ι ComplexShape.embeddingUpNat)
      (p : ℤ) (globalSectionsToHypercohomology X _ (p : ℤ) (A.homologyπ (p : ℤ) z)))
    (hypercohomologyMap X (HomologicalComplex.extendMap S.ι ComplexShape.embeddingUpNat)
      (q : ℤ) (globalSectionsToHypercohomology X _ (q : ℤ) (B.homologyπ (q : ℤ) w))) = _
  have hz := globalSectionsToHypercohomology_naturality X
    (HomologicalComplex.extendMap R.ι ComplexShape.embeddingUpNat) (p : ℤ) (A.homologyπ (p : ℤ) z)
  have hw := globalSectionsToHypercohomology_naturality X
    (HomologicalComplex.extendMap S.ι ComplexShape.embeddingUpNat) (q : ℤ) (B.homologyπ (q : ℤ) w)
  have ht := globalSectionsToHypercohomology_naturality X
    (HomologicalComplex.extendMap c ComplexShape.embeddingUpNat) ((p + q : ℕ) : ℤ)
    ((TopCat.Sheaf.globalSectionsComplexInt Y
      (((additiveSheafificationComplexFunctor Y).obj
        (additiveTensorPresheafComplex Y K L)).extend ComplexShape.embeddingUpNat)).homologyπ
          ((p + q : ℕ) : ℤ)
        (presheafSheafifiedGlobalCycle Y (additiveTensorPresheafComplex Y K L) (p + q)
          (additiveTensorPresheafGlobalSection Y K L p q a b)
          (additiveTensorPresheafGlobalSection_closed Y K L p q a b ha hb)))
  exact (congrArg₂ (fun x y => injectiveHypercohomologyTensorProduct X R.complex S.complex p q x y)
    hz.symm hw.symm).trans
      ((injectiveHypercohomologyTensorProduct_edge X R.complex S.complex p q _ _).trans
        ((congrArg (globalSectionsToHypercohomology X _ ((p + q : ℕ) : ℤ))
          (additivePresheafTensorComparison_globalCohomology Y K L R.complex S.complex
            R.ι S.ι p q a b ha hb).symm).trans ht))

end HodgeLean.Foundations.Motives
