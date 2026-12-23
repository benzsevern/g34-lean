module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMatchedCrossingsSupply
public import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreMonodromy
public import HodgeLean.Foundations.Program.G34Native.PrintedCommonWindowWalks

/-! Implication from the constructed covering, monodromy agreement and chart walks to matched crossings on the actual
printed family. The downstream period comparison retains its local period-kernel matrix input. -/

noncomputable section

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native.MarkedActualMatchedCrossings

open MarkedFullBaseAmbientFlat (HasMatchedCrossings)

local notation "actualCover" => MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
local notation "actualMonodromy" => MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "actualWalks" => printedCommonWindow_hasWalks actualCover actualMonodromy

set_option maxHeartbeats 400000 in
public theorem actual_hasMatchedCrossings_aux
    : HasMatchedCrossings actualCover actualMonodromy actualWalks :=
  MarkedFullBaseMatchedCrossingsSupply.hasMatchedCrossings_of_compactMove
    actualCover actualMonodromy actualWalks

#print axioms actual_hasMatchedCrossings_aux

end HodgeLean.Foundations.Program.G34Native.MarkedActualMatchedCrossings
