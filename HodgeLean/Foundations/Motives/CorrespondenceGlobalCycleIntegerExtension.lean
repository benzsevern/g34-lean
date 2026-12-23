module

public import HodgeLean.Foundations.Motives.CorrespondenceExtendedGlobalCycleSection
public import HodgeConjecture.Mathlib.Algebra.Homology.MapExtend
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology

@[expose] public section

/-! # Actual global cocycles under extension to integer degrees
-/
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- Extend an actual global cocycle to integer degrees and apply the canonical global-sections comparison. -/
def globalCycleIntegerExtension (Y : TopCat.{0})
    (I : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ) (n : ℕ)
    (z : (((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y).mapHomologicalComplex
      (.up ℕ)).obj I).cycles n) :
    (TopCat.Sheaf.globalSectionsComplexInt Y (I.extend ComplexShape.embeddingUpNat)).cycles (n : ℤ) :=
  HomologicalComplex.cyclesMap
    (HomologicalComplex.mapExtendCanonicalIso
      (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y) I
        ComplexShape.embeddingUpNat).inv (n : ℤ)
    (((((TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y).mapHomologicalComplex
      (.up ℕ)).obj I).extendCyclesIso ComplexShape.embeddingUpNat (j := n) rfl).inv z)

end HodgeLean.Foundations.Motives
