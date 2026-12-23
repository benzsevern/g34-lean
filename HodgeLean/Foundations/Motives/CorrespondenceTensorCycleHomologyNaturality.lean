module

public import HodgeLean.Foundations.Motives.CorrespondenceSheafTensorGlobalCycleNaturality
public import HodgeLean.Foundations.Motives.CorrespondenceSheafTensorCycleHomologyEvaluation
public import HodgeLean.Foundations.Motives.CorrespondenceAdditiveHomologyMapCycleClass

@[expose] public section

noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- The actual tensor cohomology class of global cycles is natural in both sheaf complexes. -/
theorem additiveSheafTensorGlobalCycleHomologyBilinear_naturality (Y : TopCat.{0})
    {I J I' J' : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ}
    (f : I ⟶ I') (g : J ⟶ J') (p q : ℕ)
    (z : (TopCat.Sheaf.globalSectionsComplexInt Y
      (I.extend ComplexShape.embeddingUpNat)).cycles (p : ℤ))
    (w : (TopCat.Sheaf.globalSectionsComplexInt Y
      (J.extend ComplexShape.embeddingUpNat)).cycles (q : ℤ)) :
    HomologicalComplex.homologyMap
      (extendedGlobalSectionsMap Y (additiveSheafTensorComplexMap Y f g)) ((p + q : ℕ) : ℤ)
      (additiveSheafTensorGlobalCycleHomologyBilinear Y I J p q z w) =
    additiveSheafTensorGlobalCycleHomologyBilinear Y I' J' p q
      (HomologicalComplex.cyclesMap (extendedGlobalSectionsMap Y f) (p : ℤ) z)
      (HomologicalComplex.cyclesMap (extendedGlobalSectionsMap Y g) (q : ℤ) w) := by
  rw [additiveSheafTensorGlobalCycleHomologyBilinear_apply,
    additiveComplex_homologyMap_homologyπ, additiveSheafTensorGlobalCycle_naturality,
    additiveSheafTensorGlobalCycleHomologyBilinear_apply]

end HodgeLean.Foundations.Motives
