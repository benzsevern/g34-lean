module

public import HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralResolutionCohomology

@[expose] public section

/-! Naturality of global-section homology regrading in the coefficient complex. -/
noncomputable section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open CategoryTheory HomologicalComplex
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

/-- The actual global-section complexes have the same homology after extension by zero. -/
def globalSectionsRegradeIso (X : TopCat.{0})
    (K : CochainComplex (TopCat.Sheaf AddCommGrpCat X) ℕ) (n : ℕ) :
    (TopCat.Sheaf.globalSectionsComplexInt X (K.extend ComplexShape.embeddingUpNat)
      ).homology (n : ℤ) ≅
    (((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
      ).mapHomologicalComplex (.up ℕ)).obj K).homology n :=
  homologyMapIso (mapExtendCanonicalIso
    (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X)
    K ComplexShape.embeddingUpNat) (n : ℤ) ≪≫
    (((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
      ).mapHomologicalComplex (.up ℕ)).obj K).extendHomologyIso
      ComplexShape.embeddingUpNat (j := n) rfl

/-- Regrading retains the actual global-section map of every coefficient complex. -/
theorem globalSectionsRegradeIso_naturality (X : TopCat.{0})
    {K L : CochainComplex (TopCat.Sheaf AddCommGrpCat X) ℕ} (f : K ⟶ L) (n : ℕ) :
    homologyMap
      (((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
        ).mapHomologicalComplex (.up ℤ)).map (extendMap f ComplexShape.embeddingUpNat))
      (n : ℤ) ≫ (globalSectionsRegradeIso X L n).hom =
    (globalSectionsRegradeIso X K n).hom ≫
      homologyMap
        (((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
          ).mapHomologicalComplex (.up ℕ)).map f) n := by
  dsimp only [globalSectionsRegradeIso, Iso.trans_hom, homologyMapIso]
  rw [← Category.assoc, ← homologyMap_comp,
    mapExtendCanonicalIso_naturality, homologyMap_comp, Category.assoc,
    extendHomologyIso_hom_naturality]
  simp only [Category.assoc]

#print axioms globalSectionsRegradeIso_naturality
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular
