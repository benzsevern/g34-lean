module

public import HodgeLean.Foundations.Motives.CorrespondencePresheafSectionHypercohomologyClass
public import HodgeLean.Foundations.Motives.CorrespondencePresheafSheafifiedGlobalCycleNaturality
public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveHomologyMapCycleClass

@[expose] public section

/-! # Naturality of actual section hypercohomology classes
-/
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint Opposite
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

/-- An actual presheaf complex map takes a section class to the class of its image section. -/
theorem presheafSectionHypercohomologyClass_naturality (X : Over (Spec ↧ℂ))
    {K L : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} (TopCat.of (ComplexPoint X))) ℕ}
    (f : K ⟶ L) (n : ℕ) (a : (K.X n).obj (op ⊤))
    (ha : (K.d n (n + 1)).app (op ⊤) a = 0)
    (hb : (L.d n (n + 1)).app (op ⊤) ((f.f n).app (op ⊤) a) = 0) :
    hypercohomologyMap X (HomologicalComplex.extendMap
      ((additiveSheafificationComplexFunctor _).map f) ComplexShape.embeddingUpNat) (n : ℤ)
      (presheafSectionHypercohomologyClass X K n a ha) =
    presheafSectionHypercohomologyClass X L n ((f.f n).app (op ⊤) a) hb := by
  unfold presheafSectionHypercohomologyClass
  have h := globalSectionsToHypercohomology_naturality X
    (HomologicalComplex.extendMap ((additiveSheafificationComplexFunctor _).map f)
      ComplexShape.embeddingUpNat) (n : ℤ)
    ((TopCat.Sheaf.globalSectionsComplexInt _
      (((additiveSheafificationComplexFunctor _).obj K).extend ComplexShape.embeddingUpNat)).homologyπ
        (n : ℤ) (presheafSheafifiedGlobalCycle _ K n a ha))
  exact h.symm.trans (congrArg (globalSectionsToHypercohomology X _ (n : ℤ))
    ((additiveComplex_homologyMap_homologyπ
      (extendedGlobalSectionsMap _ ((additiveSheafificationComplexFunctor _).map f)) (n : ℤ)
      (presheafSheafifiedGlobalCycle _ K n a ha)).trans
        (congrArg ((TopCat.Sheaf.globalSectionsComplexInt _
          (((additiveSheafificationComplexFunctor _).obj L).extend ComplexShape.embeddingUpNat)).homologyπ
            (n : ℤ)) (presheafSheafifiedGlobalCycle_naturality _ f n a ha hb))))

end HodgeLean.Foundations.Motives
