module

public import HodgeLean.Foundations.Motives.CorrespondencePresheafTensorGlobalCycleComparison
public import HodgeLean.Foundations.Motives.CorrespondenceSheafGlobalCohomologyTensorEvaluation
public import HodgeLean.Foundations.Motives.CorrespondenceSheafTensorCycleHomologyEvaluation
public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveHomologyMapCycleClass
public import HodgeLean.Foundations.Motives.CorrespondencePresheafTensorGlobalSectionComparison
public import HodgeLean.Foundations.Motives.CorrespondenceTensorPresheafGlobalSectionClosed
public import HodgeLean.Foundations.Motives.CorrespondenceSheafTensorGlobalCycleNaturality

@[expose] public section

/-! # Tensor comparison on actual sheafified global cocycles
-/
noncomputable section
open CategoryTheory TopologicalSpace Opposite
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

/-- The actual comparison takes a sheafified tensor class to the product of the compared global classes. -/
theorem additivePresheafTensorComparison_globalCohomology (Y : TopCat.{0})
    (K L : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} Y) ℕ)
    (I J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ)
    (f : (additiveSheafificationComplexFunctor Y).obj K ⟶ I)
    (g : (additiveSheafificationComplexFunctor Y).obj L ⟶ J)
    (p q : ℕ) (a : (K.X p).obj (op ⊤)) (b : (L.X q).obj (op ⊤))
    (ha : (K.d p (p + 1)).app (op ⊤) a = 0)
    (hb : (L.d q (q + 1)).app (op ⊤) b = 0) :
    HomologicalComplex.homologyMap
      (extendedGlobalSectionsMap Y (additivePresheafTensorComparison Y K L I J f g))
        ((p + q : ℕ) : ℤ)
      ((TopCat.Sheaf.globalSectionsComplexInt Y
        (((additiveSheafificationComplexFunctor Y).obj
          (additiveTensorPresheafComplex Y K L)).extend ComplexShape.embeddingUpNat)).homologyπ
            ((p + q : ℕ) : ℤ)
        (presheafSheafifiedGlobalCycle Y (additiveTensorPresheafComplex Y K L) (p + q)
          (additiveTensorPresheafGlobalSection Y K L p q a b)
          (additiveTensorPresheafGlobalSection_closed Y K L p q a b ha hb))) =
    additiveSheafGlobalCohomologyTensorProduct Y I J p q
      (HomologicalComplex.homologyMap (extendedGlobalSectionsMap Y f) (p : ℤ)
        ((TopCat.Sheaf.globalSectionsComplexInt Y
          (((additiveSheafificationComplexFunctor Y).obj K).extend ComplexShape.embeddingUpNat)).homologyπ
            (p : ℤ) (presheafSheafifiedGlobalCycle Y K p a ha)))
      (HomologicalComplex.homologyMap (extendedGlobalSectionsMap Y g) (q : ℤ)
        ((TopCat.Sheaf.globalSectionsComplexInt Y
          (((additiveSheafificationComplexFunctor Y).obj L).extend ComplexShape.embeddingUpNat)).homologyπ
            (q : ℤ) (presheafSheafifiedGlobalCycle Y L q b hb))) := by
  rw [additiveComplex_homologyMap_homologyπ,
    additiveComplex_homologyMap_homologyπ (extendedGlobalSectionsMap Y f),
    additiveComplex_homologyMap_homologyπ (extendedGlobalSectionsMap Y g),
    additivePresheafTensorComparison_globalCycle,
    additiveSheafGlobalCohomologyTensorProduct_apply,
    additiveSheafTensorGlobalCycleHomologyBilinear_apply]

end HodgeLean.Foundations.Motives
