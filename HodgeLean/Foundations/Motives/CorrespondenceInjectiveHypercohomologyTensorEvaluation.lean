module

public import HodgeLean.Foundations.Motives.CorrespondenceInjectiveHypercohomologyTensorProduct
public import HodgeLean.Foundations.Motives.CorrespondenceSheafGlobalCohomologyTensorEvaluation
public import HodgeLean.Foundations.Motives.CorrespondenceSheafTensorCycleHomologyEvaluation

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- The actual hypercohomology tensor operation evaluates on any pair of representing global cocycles. -/
theorem injectiveHypercohomologyTensorProduct_apply (X : Over (Spec ↧ℂ))
    (I J : CochainComplex (AnalyticAdditiveSheaf X) ℕ)
    [CochainComplex.IsKInjective (I.extend ComplexShape.embeddingUpNat)]
    [CochainComplex.IsKInjective (J.extend ComplexShape.embeddingUpNat)] (p q : ℕ)
    (z : (TopCat.Sheaf.globalSectionsComplexInt (TopCat.of (ComplexPoint X))
      (I.extend ComplexShape.embeddingUpNat)).cycles (p : ℤ))
    (w : (TopCat.Sheaf.globalSectionsComplexInt (TopCat.of (ComplexPoint X))
      (J.extend ComplexShape.embeddingUpNat)).cycles (q : ℤ)) :
    injectiveHypercohomologyTensorProduct X I J p q
      (globalSectionsToHypercohomology X (I.extend ComplexShape.embeddingUpNat) (p : ℤ)
        ((TopCat.Sheaf.globalSectionsComplexInt (TopCat.of (ComplexPoint X))
          (I.extend ComplexShape.embeddingUpNat)).homologyπ (p : ℤ) z))
      (globalSectionsToHypercohomology X (J.extend ComplexShape.embeddingUpNat) (q : ℤ)
        ((TopCat.Sheaf.globalSectionsComplexInt (TopCat.of (ComplexPoint X))
          (J.extend ComplexShape.embeddingUpNat)).homologyπ (q : ℤ) w)) =
    globalSectionsToHypercohomology X
      ((additiveSheafTensorComplex (TopCat.of (ComplexPoint X)) I J).extend
        ComplexShape.embeddingUpNat) ((p + q : ℕ) : ℤ)
      ((TopCat.Sheaf.globalSectionsComplexInt (TopCat.of (ComplexPoint X))
        ((additiveSheafTensorComplex (TopCat.of (ComplexPoint X)) I J).extend
          ComplexShape.embeddingUpNat)).homologyπ ((p + q : ℕ) : ℤ)
        (additiveSheafTensorGlobalCycle (TopCat.of (ComplexPoint X)) I J p q z w)) := by
  change (globalSectionsToHypercohomology X _ _)
    (additiveSheafGlobalCohomologyTensorProduct _ I J p q
      ((injectiveGlobalCohomologyHypercohomologyEquiv X _ (p : ℤ)).symm
        ((injectiveGlobalCohomologyHypercohomologyEquiv X _ (p : ℤ)) _))
      ((injectiveGlobalCohomologyHypercohomologyEquiv X _ (q : ℤ)).symm
        ((injectiveGlobalCohomologyHypercohomologyEquiv X _ (q : ℤ)) _))) = _
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
    additiveSheafGlobalCohomologyTensorProduct_apply,
    additiveSheafTensorGlobalCycleHomologyBilinear_apply]

end HodgeLean.Foundations.Motives
