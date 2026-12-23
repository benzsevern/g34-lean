module

public import HodgeLean.Foundations.Motives.CorrespondenceInjectiveHypercohomologyTensorEdge
public import HodgeLean.Foundations.Motives.CorrespondenceSheafGlobalCohomologyTensorNaturality

@[expose] public section

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual hypercohomology tensor operation is natural for maps between K-injective factors. -/
theorem injectiveHypercohomologyTensorProduct_naturality (X : Over (Spec ↧ℂ))
    {I J I' J' : CochainComplex (AnalyticAdditiveSheaf X) ℕ}
    [CochainComplex.IsKInjective (I.extend ComplexShape.embeddingUpNat)]
    [CochainComplex.IsKInjective (J.extend ComplexShape.embeddingUpNat)]
    [CochainComplex.IsKInjective (I'.extend ComplexShape.embeddingUpNat)]
    [CochainComplex.IsKInjective (J'.extend ComplexShape.embeddingUpNat)]
    (f : I ⟶ I') (g : J ⟶ J') (p q : ℕ)
    (α : ℍ^(p : ℤ)(X; I.extend ComplexShape.embeddingUpNat))
    (β : ℍ^(q : ℤ)(X; J.extend ComplexShape.embeddingUpNat)) :
    hypercohomologyMap X
      (HomologicalComplex.extendMap (additiveSheafTensorComplexMap (TopCat.of (ComplexPoint X)) f g)
        ComplexShape.embeddingUpNat) ((p + q : ℕ) : ℤ)
      (injectiveHypercohomologyTensorProduct X I J p q α β) =
    injectiveHypercohomologyTensorProduct X I' J' p q
      (hypercohomologyMap X (HomologicalComplex.extendMap f ComplexShape.embeddingUpNat) (p : ℤ) α)
      (hypercohomologyMap X (HomologicalComplex.extendMap g ComplexShape.embeddingUpNat) (q : ℤ) β) := by
  obtain ⟨a, rfl⟩ := (globalSectionsToHypercohomology_bijective_of_isKInjective X
    (I.extend ComplexShape.embeddingUpNat) (p : ℤ)).surjective α
  obtain ⟨b, rfl⟩ := (globalSectionsToHypercohomology_bijective_of_isKInjective X
    (J.extend ComplexShape.embeddingUpNat) (q : ℤ)).surjective β
  have ha := globalSectionsToHypercohomology_naturality X
    (HomologicalComplex.extendMap f ComplexShape.embeddingUpNat) (p : ℤ) a
  have hb := globalSectionsToHypercohomology_naturality X
    (HomologicalComplex.extendMap g ComplexShape.embeddingUpNat) (q : ℤ) b
  exact (congrArg
    (hypercohomologyMap X
      (HomologicalComplex.extendMap (additiveSheafTensorComplexMap (TopCat.of (ComplexPoint X)) f g)
        ComplexShape.embeddingUpNat) ((p + q : ℕ) : ℤ))
    (injectiveHypercohomologyTensorProduct_edge X I J p q a b)).trans
      ((globalSectionsToHypercohomology_naturality X
        (HomologicalComplex.extendMap
          (additiveSheafTensorComplexMap (TopCat.of (ComplexPoint X)) f g)
          ComplexShape.embeddingUpNat) ((p + q : ℕ) : ℤ)
        (additiveSheafGlobalCohomologyTensorProduct (TopCat.of (ComplexPoint X)) I J p q a b)).symm.trans
        ((congrArg (globalSectionsToHypercohomology X _ ((p + q : ℕ) : ℤ))
          (additiveSheafGlobalCohomologyTensorProduct_naturality
            (TopCat.of (ComplexPoint X)) f g p q a b)).trans
          ((injectiveHypercohomologyTensorProduct_edge X I' J' p q
            (HomologicalComplex.homologyMap
              (extendedGlobalSectionsMap (TopCat.of (ComplexPoint X)) f) (p : ℤ) a)
            (HomologicalComplex.homologyMap
              (extendedGlobalSectionsMap (TopCat.of (ComplexPoint X)) g) (q : ℤ) b)).symm.trans
            (congrArg₂ (fun x y => injectiveHypercohomologyTensorProduct X I' J' p q x y) ha hb))))

end HodgeLean.Foundations.Motives
