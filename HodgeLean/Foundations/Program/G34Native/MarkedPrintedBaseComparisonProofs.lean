module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPrintedBaseComparisonDefs

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native.MarkedPrintedBaseComparison

theorem fullBaseIndex_eq_slit_aux
    (b : boundary_punctured 17) (hb : ∀ j, 0 < (b.val j).re) :
    fullBaseIndex b = MarkedPrintedUnitSlit.select (MarkedPrintedUnitSlit.point b hb) :=
  MarkedFullBaseGlobalSheet.MarkedFullBaseGlobalSheetDefs.centreIndex_eq_rootPlumbingSelector b hb

#print axioms fullBaseIndex_eq_slit_aux

end HodgeLean.Foundations.Program.G34Native.MarkedPrintedBaseComparison
