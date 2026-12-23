module

public import HodgeLean.Foundations.Motives.CorrespondenceExtendedGlobalCycleSection

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- Global sections of an extended nonnegative sheaf complex vanish in negative degrees. -/
theorem extendedGlobalSections_isZero_X_negative (Y : TopCat.{0})
    (I : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ)
    (n : ℤ) (hn : n < 0) :
    IsZero ((TopCat.Sheaf.globalSectionsComplexInt Y
      (I.extend ComplexShape.embeddingUpNat)).X n) := by
  change IsZero ((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y).obj
    ((I.extend ComplexShape.embeddingUpNat).X n))
  apply (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y).map_isZero
  apply I.isZero_extend_X ComplexShape.embeddingUpNat n
  intro i hi
  change (i : ℤ) = n at hi
  omega

end HodgeLean.Foundations.Motives
