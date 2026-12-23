module

public import HodgeLean.Foundations.Motives.CorrespondenceSheafTensorGlobalCycle
public import HodgeLean.Foundations.Motives.CorrespondenceExtendedGlobalCycleSectionRecovery

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives

/-- The actual global tensor cocycle has the tensor of the two extracted sections. -/
theorem additiveSheafTensorGlobalCycle_section (Y : TopCat.{0})
    (I J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ) (p q : ℕ)
    (z : (TopCat.Sheaf.globalSectionsComplexInt Y
      (I.extend ComplexShape.embeddingUpNat)).cycles (p : ℤ))
    (w : (TopCat.Sheaf.globalSectionsComplexInt Y
      (J.extend ComplexShape.embeddingUpNat)).cycles (q : ℤ)) :
    extendedGlobalCycleSection Y (additiveSheafTensorComplex Y I J) (p + q)
      (additiveSheafTensorGlobalCycle Y I J p q z w) =
    additiveSheafTensorGlobalSection Y I J p q
      (extendedGlobalCycleSection Y I p z) (extendedGlobalCycleSection Y J q w) :=
  extendedGlobalCycleOfSection_section _ _ _ _ _

end HodgeLean.Foundations.Motives
