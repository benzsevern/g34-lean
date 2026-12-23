module

public import HodgeLean.Foundations.Motives.CorrespondenceExtendedGlobalCycleRecovery

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace Opposite
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- Actual global cocycles of an integer extension identify additively with closed sections in the original degree. -/
def extendedGlobalCycleSectionAddEquiv (Y : TopCat.{0})
    (I : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ) (n : ℕ) :
    (TopCat.Sheaf.globalSectionsComplexInt Y
      (I.extend ComplexShape.embeddingUpNat)).cycles (n : ℤ) ≃+
        AddMonoidHom.ker ((I.d n (n + 1)).hom.app (op ⊤)).hom where
  toFun z := ⟨extendedGlobalCycleSection Y I n z, extendedGlobalCycleSection_closed Y I n z⟩
  invFun s := extendedGlobalCycleOfSection Y I n s.val s.property
  left_inv z := extendedGlobalCycleSection_cycle Y I n z
  right_inv s := Subtype.ext (extendedGlobalCycleOfSection_section Y I n s.val s.property)
  map_add' z w := Subtype.ext (by
    let G := TopCat.Sheaf.globalSectionsComplexInt Y (I.extend ComplexShape.embeddingUpNat)
    let a := (I.extendXIso ComplexShape.embeddingUpNat (i := n) rfl).hom.hom.app (op ⊤)
    change a (G.iCycles (n : ℤ) (z + w)) = a (G.iCycles (n : ℤ) z) + a (G.iCycles (n : ℤ) w)
    exact (congrArg a (map_add (G.iCycles (n : ℤ)).hom z w)).trans
      (map_add a.hom _ _))

end HodgeLean.Foundations.Motives
