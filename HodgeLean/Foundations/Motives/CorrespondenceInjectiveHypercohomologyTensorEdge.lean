module

public import HodgeLean.Foundations.Motives.CorrespondenceInjectiveHypercohomologyTensorProduct

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- The actual tensor operation commutes with both K-injective edge equivalences. -/
theorem injectiveHypercohomologyTensorProduct_edge (X : Over (Spec ↧ℂ))
    (I J : CochainComplex (AnalyticAdditiveSheaf X) ℕ)
    [CochainComplex.IsKInjective (I.extend ComplexShape.embeddingUpNat)]
    [CochainComplex.IsKInjective (J.extend ComplexShape.embeddingUpNat)] (p q : ℕ)
    (α : (TopCat.Sheaf.globalSectionsComplexInt (TopCat.of (ComplexPoint X))
      (I.extend ComplexShape.embeddingUpNat)).homology (p : ℤ))
    (β : (TopCat.Sheaf.globalSectionsComplexInt (TopCat.of (ComplexPoint X))
      (J.extend ComplexShape.embeddingUpNat)).homology (q : ℤ)) :
    injectiveHypercohomologyTensorProduct X I J p q
      (globalSectionsToHypercohomology X (I.extend ComplexShape.embeddingUpNat) (p : ℤ) α)
      (globalSectionsToHypercohomology X (J.extend ComplexShape.embeddingUpNat) (q : ℤ) β) =
    globalSectionsToHypercohomology X
      ((additiveSheafTensorComplex (TopCat.of (ComplexPoint X)) I J).extend
        ComplexShape.embeddingUpNat) ((p + q : ℕ) : ℤ)
      (additiveSheafGlobalCohomologyTensorProduct (TopCat.of (ComplexPoint X)) I J p q α β) := by
  change (globalSectionsToHypercohomology X _ _)
    (additiveSheafGlobalCohomologyTensorProduct _ I J p q
      ((injectiveGlobalCohomologyHypercohomologyEquiv X _ (p : ℤ)).symm
        ((injectiveGlobalCohomologyHypercohomologyEquiv X _ (p : ℤ)) α))
      ((injectiveGlobalCohomologyHypercohomologyEquiv X _ (q : ℤ)).symm
        ((injectiveGlobalCohomologyHypercohomologyEquiv X _ (q : ℤ)) β))) = _
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

end HodgeLean.Foundations.Motives
