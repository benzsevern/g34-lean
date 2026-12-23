module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingRetainedSlots

@[expose] public section

noncomputable section
open HodgeLean.Papers

namespace HodgeLean.Foundations.Program.G34Native

open Set Topology in
theorem retainedSlotMatrices_aux {C : GaloisCurveCover PrintedReflectionGroup 20}
    {P : ∀ (b : Fin 20 → OnePoint ℂ) (y : ↥(Set.range b)ᶜ),
      (Fin 20 → FundamentalGroup ↥(Set.range b)ᶜ y) → Prop}
    (d : NielsenPeripheralCoverExport.RetainsData C P)
    (hroot : C.root = printedMonodromy)
    (pair : Σ q : C.puncturedBase, Fin 20 → FundamentalGroup C.puncturedBase q)
    (hpair : (⟨d.y, d.gamma⟩ : Σ q : C.puncturedBase,
      Fin 20 → FundamentalGroup C.puncturedBase q) = pair) :
    ∃ u : C.puncturedMap ⁻¹' {pair.1}, ∀ j,
      printedMatrix ((C.puncturedMap_isQuotientCoveringMap.fundamentalGroupToMulOpposite
        u (pair.2 j)).unop) = g34h_tuple skelg34_omega j.rev := by
  subst pair
  refine ⟨d.x, fun j ↦ ?_⟩
  have hlabel := congrArg MulOpposite.unop (d.monodromy j)
  exact (congrArg printedMatrix (hlabel.trans (congrFun hroot j.rev))).trans
    (congrFun printedMonodromy_matrix j.rev)

end HodgeLean.Foundations.Program.G34Native
