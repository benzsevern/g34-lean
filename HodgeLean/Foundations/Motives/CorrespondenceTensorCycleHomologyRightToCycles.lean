module

public import HodgeLean.Foundations.Motives.CorrespondenceSheafTensorCycleHomologyEvaluation
public import HodgeLean.Foundations.Motives.CorrespondenceSheafTensorRightBoundaryClass
public import HodgeLean.Foundations.Motives.CorrespondenceExtendedGlobalToCycles

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace Opposite
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- The actual bilinear tensor class map kills the image of the right boundary-cycle map. -/
theorem additiveSheafTensorGlobalCycleHomologyBilinear_toCycles_right (Y : TopCat.{0})
    (I J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ) (p q : ℕ)
    (z : (TopCat.Sheaf.globalSectionsComplexInt Y
      (I.extend ComplexShape.embeddingUpNat)).cycles (p : ℤ))
    (x : (TopCat.Sheaf.globalSectionsComplexInt Y
      (J.extend ComplexShape.embeddingUpNat)).X (q : ℤ)) :
    additiveSheafTensorGlobalCycleHomologyBilinear Y I J p (q + 1) z
      ((TopCat.Sheaf.globalSectionsComplexInt Y
        (J.extend ComplexShape.embeddingUpNat)).toCycles (q : ℤ) ((q + 1 : ℕ) : ℤ) x) = 0 := by
  rw [additiveSheafTensorGlobalCycleHomologyBilinear_apply,
    extendedGlobal_toCycles_eq_cycleOfSection Y J q (q + 1) x]
  exact additiveSheafTensorGlobalCycle_right_boundary_homology Y I J p q z
    (((J.extendXIso ComplexShape.embeddingUpNat (i := q) rfl).hom.hom.app (op ⊤)) x)

end HodgeLean.Foundations.Motives
