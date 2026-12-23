module

public import HodgeLean.Foundations.Motives.CorrespondenceSheafTensorCycleHomologyEvaluation
public import HodgeLean.Foundations.Motives.CorrespondenceSheafTensorLeftBoundaryClass
public import HodgeLean.Foundations.Motives.CorrespondenceExtendedGlobalToCycles

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace Opposite
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- The actual bilinear tensor class map kills the image of the left boundary-cycle map. -/
theorem additiveSheafTensorGlobalCycleHomologyBilinear_toCycles_left (Y : TopCat.{0})
    (I J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ) (p q : ℕ)
    (x : (TopCat.Sheaf.globalSectionsComplexInt Y
      (I.extend ComplexShape.embeddingUpNat)).X (p : ℤ))
    (w : (TopCat.Sheaf.globalSectionsComplexInt Y
      (J.extend ComplexShape.embeddingUpNat)).cycles (q : ℤ)) :
    additiveSheafTensorGlobalCycleHomologyBilinear Y I J (p + 1) q
      ((TopCat.Sheaf.globalSectionsComplexInt Y
        (I.extend ComplexShape.embeddingUpNat)).toCycles (p : ℤ) ((p + 1 : ℕ) : ℤ) x) w = 0 := by
  rw [additiveSheafTensorGlobalCycleHomologyBilinear_apply,
    extendedGlobal_toCycles_eq_cycleOfSection Y I p (p + 1) x]
  exact additiveSheafTensorGlobalCycle_left_boundary_homology Y I J p q
    (((I.extendXIso ComplexShape.embeddingUpNat (i := p) rfl).hom.hom.app (op ⊤)) x) w

end HodgeLean.Foundations.Motives
