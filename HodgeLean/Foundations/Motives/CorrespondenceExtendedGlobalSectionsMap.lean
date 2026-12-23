module

public import HodgeLean.Foundations.Motives.CorrespondenceExtendedGlobalCycleSection

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option backward.isDefEq.respectTransparency false

/-- The actual global-sections map induced by a map of nonnegative sheaf complexes after extension. -/
def extendedGlobalSectionsMap (Y : TopCat.{0})
    {I J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ} (f : I ⟶ J) :
    TopCat.Sheaf.globalSectionsComplexInt Y (I.extend ComplexShape.embeddingUpNat) ⟶
      TopCat.Sheaf.globalSectionsComplexInt Y (J.extend ComplexShape.embeddingUpNat) :=
  ((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y).mapHomologicalComplex
    (.up ℤ)).map (HomologicalComplex.extendMap f ComplexShape.embeddingUpNat)

end HodgeLean.Foundations.Motives
