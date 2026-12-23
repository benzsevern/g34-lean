module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedReferenceMeridianCellLassosDefs

/-! Implication from the selected-cell path and coordinate certificate to based
lasso agreement on the powered reference fibre. This helper reads the supplied
certificate fields. -/

public section

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Papers

namespace HodgeLean.Foundations.Program.G34Native.MarkedReferenceMeridianGeometry

open MarkedFullBaseGlobalSheet (centreInfinity referenceParameter)
open MarkedFullBaseTransportedSlitsChecks (poweredAppendixClasses)
open MarkedReferencePrymEndpoint (boundaryAnchor)

local notation "Data" => MarkedDiagonalIntegralData
  (markedRootPlumbingChart markedRootPlumbingExponent)
  (markedRootPlumbingSelector markedRootPlumbingExponent)

/-- Rebase the loop of two successive regular edges in the selected cellular marking.
Source: G34 v1.5, Appendix A; `PeripheralBaseCells.arc_class` and
`SelectedCellAppendixLassos.appendix`. -/
theorem selected_cell_appendix_lasso
    (D : Data) (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter)
    (A : SelectedCellAppendixLassos D hr href) (i : Fin 20) :
    let m := referencePuncturedMove D hr href
    let loop := (A.baseCells.arc i).trans (A.baseCells.arc (finRotate 20 i)).symm
    FundamentalGroup.fromPath ((A.rebase.trans
      ((FundamentalGroup.map ⟨m, m.continuous⟩ A.basepoint
        (FundamentalGroup.fromPath ⟦loop⟧)).asHom)).trans A.rebase.symm) =
      poweredAppendixClasses i := by
  let m := referencePuncturedMove D hr href
  exact (congrArg (fun γ ↦ FundamentalGroup.fromPath ((A.rebase.trans
    ((FundamentalGroup.map ⟨m, m.continuous⟩ A.basepoint γ).asHom)).trans A.rebase.symm))
    (A.baseCells.arc_class i)).trans (A.appendix i)

example
    (D : Data) (hr : D.radius = markedRootPlumbingRadius)
    (href : boundaryAnchor D = referenceParameter)
    (A : SelectedCellAppendixLassos D hr href) (i : Fin 20) :
    let m := referencePuncturedMove D hr href
    let loop := (A.baseCells.arc i).trans (A.baseCells.arc (finRotate 20 i)).symm
    FundamentalGroup.fromPath ((A.rebase.trans
      ((FundamentalGroup.map ⟨m, m.continuous⟩ A.basepoint
        (FundamentalGroup.fromPath ⟦loop⟧)).asHom)).trans A.rebase.symm) =
      poweredAppendixClasses i :=
  selected_cell_appendix_lasso D hr href A i

#print axioms selected_cell_appendix_lasso

end HodgeLean.Foundations.Program.G34Native.MarkedReferenceMeridianGeometry
