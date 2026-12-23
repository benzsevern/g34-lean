module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedActualMatchedCrossingsProofs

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

/-- The covering, monodromy agreement and walks are those of the actual period comparison.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3), v1.5, §3.2, proof of Lemma 3.5 (checked against source). -/
public theorem actual_hasMatchedCrossings
    : HasMatchedCrossings actualCover actualMonodromy actualWalks :=
  actual_hasMatchedCrossings_aux

#print axioms actual_hasMatchedCrossings

end HodgeLean.Foundations.Program.G34Native.MarkedActualMatchedCrossings
