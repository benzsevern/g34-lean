module

public import HodgeLean.Foundations.Motives.CorrespondenceExtendedGlobalCycleSectionNaturality
public import HodgeLean.Foundations.Motives.CorrespondenceExtendedGlobalCycleClosedSectionEquiv
public import HodgeLean.Foundations.Motives.CorrespondenceSheafTensorGlobalCycleSection
public import HodgeLean.Foundations.Motives.CorrespondenceSheafTensorSectionNaturality

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- Actual tensor cocycles commute with maps of both sheaf complexes. -/
theorem additiveSheafTensorGlobalCycle_naturality (Y : TopCat.{0})
    {I J I' J' : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ}
    (f : I ⟶ I') (g : J ⟶ J') (p q : ℕ)
    (z : (TopCat.Sheaf.globalSectionsComplexInt Y
      (I.extend ComplexShape.embeddingUpNat)).cycles (p : ℤ))
    (w : (TopCat.Sheaf.globalSectionsComplexInt Y
      (J.extend ComplexShape.embeddingUpNat)).cycles (q : ℤ)) :
    HomologicalComplex.cyclesMap
      (extendedGlobalSectionsMap Y (additiveSheafTensorComplexMap Y f g))
        ((p + q : ℕ) : ℤ) (additiveSheafTensorGlobalCycle Y I J p q z w) =
    additiveSheafTensorGlobalCycle Y I' J' p q
      (HomologicalComplex.cyclesMap (extendedGlobalSectionsMap Y f) (p : ℤ) z)
      (HomologicalComplex.cyclesMap (extendedGlobalSectionsMap Y g) (q : ℤ) w) := by
  apply (extendedGlobalCycleSectionAddEquiv Y (additiveSheafTensorComplex Y I' J')
    (p + q)).injective
  apply Subtype.ext
  change extendedGlobalCycleSection Y (additiveSheafTensorComplex Y I' J') (p + q) _ =
    extendedGlobalCycleSection Y (additiveSheafTensorComplex Y I' J') (p + q) _
  rw [extendedGlobalCycleSection_naturality, additiveSheafTensorGlobalCycle_section,
    additiveSheafTensorGlobalCycle_section, extendedGlobalCycleSection_naturality,
    extendedGlobalCycleSection_naturality, additiveSheafTensorGlobalSection_naturality]

end HodgeLean.Foundations.Motives
