module

public import HodgeLean.Foundations.Motives.CorrespondenceExtendedGlobalCycleOfSection

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace Opposite
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- The constructed actual global cocycle has the prescribed transported section under the cycle inclusion. -/
theorem extendedGlobalCycleOfSection_iCycles (Y : TopCat.{0})
    (I : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ) (n : ℕ)
    (s : (I.X n).obj.obj (op ⊤))
    (hs : (I.d n (n + 1)).hom.app (op ⊤) s = 0) :
    (TopCat.Sheaf.globalSectionsComplexInt Y (I.extend ComplexShape.embeddingUpNat)).iCycles (n : ℤ)
      (extendedGlobalCycleOfSection Y I n s hs) =
    ((I.extendXIso ComplexShape.embeddingUpNat (i := n) rfl).inv.hom.app (op ⊤)) s := by
  unfold extendedGlobalCycleOfSection
  exact ShortComplex.abCyclesIso_inv_apply_iCycles _ _

end HodgeLean.Foundations.Motives
