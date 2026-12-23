module

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseE2MarkingProofs
import HodgeLean.Foundations.Program.G34Native.PrintedRankOneReflection

/-! Implication from the reference chart homotopy to one change of base for the
reversed export tuple. -/

public section

noncomputable section

open Set HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseE2Marking

open MarkedFullBaseGlobalSheet (centreCover centreIndex centreInfinity referenceParameter)
open MarkedFullBaseTransportedSlitsChecks (poweredAppendixClasses)

local notation "Dref" => centreCover referenceParameter
local notation "yref" => centreInfinity referenceParameter

set_option quotPrecheck false in
local notation "exported" =>
  (centreIndex referenceParameter).suppliedCover (by decide : 2 ≤ 20)
    printedMonodromy_nielsen printedMonodromy_nontrivial
    (MarkedFullBaseGlobalSheet.MarkedFullBaseGlobalSheetDefs.centrePresentation referenceParameter)

/-- Compare both reference charts in the powered complement.
Source: `ReferenceExportChartHomotopy`. -/
theorem reference_export_chart_homotopy :
    ReferenceExportChartHomotopy := reference_export_chart_homotopy_aux

/-- Rebase the retained generators using the homotopy evaluated at their common basepoint.
Source: `appendix_source_classes_compare` and `Path.Homotopic.map_trans_evalAt`. -/
theorem reference_export_reversed_classes (h : ReferenceExportChartHomotopy) :
    ∃ a : Path.Homotopic.Quotient yref (exported).2.y,
      ∀ j : Fin 20,
        FundamentalGroup.fromPath (((a.trans ((exported).2.gamma j.rev).asHom).trans a.symm)) =
          poweredAppendixClasses j := reference_export_reversed_classes_aux h

example : ReferenceExportChartHomotopy := reference_export_chart_homotopy

example (h : ReferenceExportChartHomotopy) :
    ∃ a : Path.Homotopic.Quotient yref (exported).2.y,
      ∀ j : Fin 20,
        FundamentalGroup.fromPath (((a.trans ((exported).2.gamma j.rev).asHom).trans a.symm)) =
          poweredAppendixClasses j :=
  reference_export_reversed_classes h

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseE2Marking
