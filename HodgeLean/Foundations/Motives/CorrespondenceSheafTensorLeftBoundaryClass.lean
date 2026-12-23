module

public import HodgeLean.Foundations.Motives.CorrespondenceSheafTensorGlobalCycleSection
public import HodgeLean.Foundations.Motives.CorrespondenceExtendedGlobalCycleClosedSectionEquiv
public import HodgeLean.Foundations.Motives.CorrespondenceSheafTensorLeftBoundary
public import HodgeLean.Foundations.Motives.CorrespondenceSheafTensorGlobalCycle
public import HodgeLean.Foundations.Motives.CorrespondenceExtendedGlobalCycleBoundary
public import HodgeLean.Foundations.Motives.CorrespondenceExtendedGlobalCycleSectionRecovery
public import HodgeLean.Foundations.Motives.CorrespondenceExtendedGlobalCycleClosed
public import HodgeLean.Foundations.Motives.CorrespondenceSheafDifferentialSectionClosed

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace Opposite
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- An actual left boundary tensored with a global cocycle has zero tensor cohomology class. -/
theorem additiveSheafTensorGlobalCycle_left_boundary_homology (Y : TopCat.{0})
    (I J : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ) (p q : ℕ)
    (a : (I.X p).obj.obj (op ⊤))
    (w : (TopCat.Sheaf.globalSectionsComplexInt Y
      (J.extend ComplexShape.embeddingUpNat)).cycles (q : ℤ)) :
    (TopCat.Sheaf.globalSectionsComplexInt Y
      ((additiveSheafTensorComplex Y I J).extend ComplexShape.embeddingUpNat)).homologyπ
        (((p + 1) + q : ℕ) : ℤ)
        (additiveSheafTensorGlobalCycle Y I J (p + 1) q
          (extendedGlobalCycleOfSection Y I (p + 1) ((I.d p (p + 1)).hom.app (op ⊤) a)
            (additiveSheafComplex_differential_section_closed Y I p (p + 1) a)) w) = 0 := by
  let T := additiveSheafTensorComplex Y I J
  let v := additiveSheafTensorGlobalSection Y I J p q a (extendedGlobalCycleSection Y J q w)
  let b := extendedGlobalCycleOfSection Y T ((p + 1) + q)
    ((T.d (p + q) ((p + 1) + q)).hom.app (op ⊤) v)
    (additiveSheafComplex_differential_section_closed Y T (p + q) ((p + 1) + q) v)
  have hc : additiveSheafTensorGlobalCycle Y I J (p + 1) q
      (extendedGlobalCycleOfSection Y I (p + 1) ((I.d p (p + 1)).hom.app (op ⊤) a)
        (additiveSheafComplex_differential_section_closed Y I p (p + 1) a)) w = b := by
    apply (extendedGlobalCycleSectionAddEquiv Y T ((p + 1) + q)).injective
    apply Subtype.ext
    change extendedGlobalCycleSection Y T ((p + 1) + q) _ =
      extendedGlobalCycleSection Y T ((p + 1) + q) b
    dsimp only [b, T]
    simp only [additiveSheafTensorGlobalCycle_section, extendedGlobalCycleOfSection_section]
    exact (additiveSheafTensorGlobalSection_left_boundary Y I J p q a
      (extendedGlobalCycleSection Y J q w) (extendedGlobalCycleSection_closed Y J q w)).symm
  rw [hc]
  exact extendedGlobalCycleOfSection_homologyπ_boundary Y T (p + q) ((p + 1) + q) v
    (additiveSheafComplex_differential_section_closed Y T (p + q) ((p + 1) + q) v)

end HodgeLean.Foundations.Motives
