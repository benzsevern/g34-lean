module

public import HodgeConjecture.Definitions.AlgebraicGeometry.Cohomology.GlobalSections
public import Mathlib.Algebra.Homology.Embedding.Extend

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace Opposite
namespace HodgeLean.Foundations.Motives

/-- Read a global cocycle in an extended nonnegative sheaf complex as a section of its original term. -/
def extendedGlobalCycleSection (Y : TopCat.{0})
    (I : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ) (n : ℕ)
    (z : (TopCat.Sheaf.globalSectionsComplexInt Y
      (I.extend ComplexShape.embeddingUpNat)).cycles (n : ℤ)) : (I.X n).obj.obj (op ⊤) :=
  ((I.extendXIso ComplexShape.embeddingUpNat (i := n) rfl).hom.hom.app (op ⊤))
    ((TopCat.Sheaf.globalSectionsComplexInt Y
      (I.extend ComplexShape.embeddingUpNat)).iCycles (n : ℤ) z)

end HodgeLean.Foundations.Motives
