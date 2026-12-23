module

public import HodgeLean.Foundations.Motives.CorrespondenceExtendedGlobalCycleOfSectionEvaluation

@[expose] public section

noncomputable section
open CategoryTheory TopologicalSpace Opposite
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

/-- Extracting the original-degree section recovers the input of the actual cocycle constructor. -/
theorem extendedGlobalCycleOfSection_section (Y : TopCat.{0})
    (I : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} Y) ℕ) (n : ℕ)
    (s : (I.X n).obj.obj (op ⊤))
    (hs : (I.d n (n + 1)).hom.app (op ⊤) s = 0) :
    extendedGlobalCycleSection Y I n (extendedGlobalCycleOfSection Y I n s hs) = s := by
  unfold extendedGlobalCycleSection
  rw [extendedGlobalCycleOfSection_iCycles]
  exact ConcreteCategory.congr_hom
    (congrArg (fun f : I.X n ⟶ I.X n => f.hom.app (op ⊤))
      (I.extendXIso ComplexShape.embeddingUpNat (i := n) rfl).inv_hom_id) s

end HodgeLean.Foundations.Motives
