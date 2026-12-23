module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMatchedCrossingsSupplyProofs

/-! Implication from the printed compact cover and its selected chart walks to matched crossings on integral homology.
-/

noncomputable section

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMatchedCrossingsSupply

open MarkedFullBaseAmbientFlat (HasMatchedCrossings)
open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)

/-- The pathwise representatives from the compact walk supply the oriented crossing construction.
Source: Weil classes on abelian sixfolds and eightfolds of Weil type for ℚ(√−3), v1.5, §3.2, proof of Lemma 3.5 (checked against source). -/
public theorem hasMatchedCrossings_of_compactMove
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono))) :
    HasMatchedCrossings hcover hmono walks :=
  hasMatchedCrossings_of_compactMove_aux hcover hmono walks

#print axioms hasMatchedCrossings_of_compactMove

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMatchedCrossingsSupply
