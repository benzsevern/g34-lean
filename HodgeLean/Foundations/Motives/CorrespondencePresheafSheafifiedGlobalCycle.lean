module

public import HodgeLean.Foundations.Motives.CorrespondenceSheafificationSectionClosed
public import HodgeLean.Foundations.Motives.CorrespondenceExtendedGlobalCycleOfSection

@[expose] public section

/-! # Global cocycles from actual closed presheaf sections
-/
noncomputable section
open CategoryTheory TopologicalSpace Opposite
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

/-- Sheafify a closed presheaf section and regard it as a cocycle of the integer extension. -/
def presheafSheafifiedGlobalCycle (Y : TopCat.{0})
    (K : CochainComplex (TopCat.Presheaf AddCommGrpCat.{0} Y) ℕ) (n : ℕ)
    (a : (K.X n).obj (op ⊤)) (ha : (K.d n (n + 1)).app (op ⊤) a = 0) :
    (TopCat.Sheaf.globalSectionsComplexInt Y
      (((additiveSheafificationComplexFunctor Y).obj K).extend
        ComplexShape.embeddingUpNat)).cycles (n : ℤ) :=
  extendedGlobalCycleOfSection Y ((additiveSheafificationComplexFunctor Y).obj K) n
    (((additivePresheafComplexSheafificationUnit Y K).f n).app (op ⊤) a)
    (additivePresheafComplexSheafificationUnit_section_closed Y K n a ha)

end HodgeLean.Foundations.Motives
