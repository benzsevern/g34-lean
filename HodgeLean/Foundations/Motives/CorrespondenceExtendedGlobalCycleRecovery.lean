module

public import HodgeLean.Foundations.Motives.CorrespondenceExtendedGlobalCycleSectionRecovery
public import HodgeLean.Foundations.Motives.CorrespondenceExtendedGlobalCycleClosed

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace Opposite
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- Reconstructing an actual global cocycle from its extracted closed section recovers that cocycle. -/
theorem extendedGlobalCycleSection_cycle (Y : TopCat.{0})
    (I : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ) (n : ℕ)
    (z : (TopCat.Sheaf.globalSectionsComplexInt Y
      (I.extend ComplexShape.embeddingUpNat)).cycles (n : ℤ)) :
    extendedGlobalCycleOfSection Y I n (extendedGlobalCycleSection Y I n z)
      (extendedGlobalCycleSection_closed Y I n z) = z := by
  let G := TopCat.Sheaf.globalSectionsComplexInt Y (I.extend ComplexShape.embeddingUpNat)
  apply (AddCommGrpCat.mono_iff_injective (G.iCycles (n : ℤ))).mp inferInstance
  rw [extendedGlobalCycleOfSection_iCycles]
  change ((I.extendXIso ComplexShape.embeddingUpNat (i := n) rfl).inv.hom.app (op ⊤))
    (((I.extendXIso ComplexShape.embeddingUpNat (i := n) rfl).hom.hom.app (op ⊤))
      (G.iCycles (n : ℤ) z)) = G.iCycles (n : ℤ) z
  exact ConcreteCategory.congr_hom
    (congrArg (fun f : (I.extend ComplexShape.embeddingUpNat).X (n : ℤ) ⟶
        (I.extend ComplexShape.embeddingUpNat).X (n : ℤ) => f.hom.app (op ⊤))
      (I.extendXIso ComplexShape.embeddingUpNat (i := n) rfl).hom_inv_id) (G.iCycles (n : ℤ) z)

end HodgeLean.Foundations.Motives
