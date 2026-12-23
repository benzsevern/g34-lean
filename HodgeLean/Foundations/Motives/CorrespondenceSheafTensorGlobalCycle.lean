module

public import HodgeLean.Foundations.Motives.CorrespondenceSheafTensorGlobalSectionClosed
public import HodgeLean.Foundations.Motives.CorrespondenceExtendedGlobalCycleOfSection
public import HodgeLean.Foundations.Motives.CorrespondenceExtendedGlobalCycleClosed

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives

/-- Two actual global cocycles give an actual cocycle in the integer-indexed sheaf tensor complex. -/
def additiveSheafTensorGlobalCycle (Y : TopCat.{0})
    (I J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ) (p q : ℕ)
    (z : (TopCat.Sheaf.globalSectionsComplexInt Y
      (I.extend ComplexShape.embeddingUpNat)).cycles (p : ℤ))
    (w : (TopCat.Sheaf.globalSectionsComplexInt Y
      (J.extend ComplexShape.embeddingUpNat)).cycles (q : ℤ)) :
    (TopCat.Sheaf.globalSectionsComplexInt Y
      ((additiveSheafTensorComplex Y I J).extend ComplexShape.embeddingUpNat)).cycles
        ((p + q : ℕ) : ℤ) :=
  extendedGlobalCycleOfSection Y (additiveSheafTensorComplex Y I J) (p + q)
    (additiveSheafTensorGlobalSection Y I J p q
      (extendedGlobalCycleSection Y I p z) (extendedGlobalCycleSection Y J q w))
    (additiveSheafTensorGlobalSection_closed Y I J p q
      (extendedGlobalCycleSection Y I p z) (extendedGlobalCycleSection Y J q w)
      (extendedGlobalCycleSection_closed Y I p z) (extendedGlobalCycleSection_closed Y J q w))

end HodgeLean.Foundations.Motives
