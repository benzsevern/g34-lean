module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseAmbientFlatDefs
public import HodgeLean.Foundations.Program.G34Native.PrintedCommonWindowOrientedWalk

/-! Implication from the printed compact cover and its selected chart walks to matched crossings on integral homology.
-/

noncomputable section

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMatchedCrossingsSupply

open MarkedFullBaseAmbientFlat (HasMatchedCrossings)
open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)

set_option maxHeartbeats 400000 in
public theorem hasMatchedCrossings_of_compactMove_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono))) :
    HasMatchedCrossings hcover hmono walks := by
  intro b c path
  exact MarkedFullBaseMatchedCrossings.matchedCrossings_of_orientedRepresentatives
    MarkedFullBaseGlobalSheet.centreCover
    (compactMove (printedCommonWindowFamily hcover hmono) walks)
    (fun {_ _} p ↦
      PrintedCommonWindowOrientedWalk.compactMove_exists_orientedRepresentative hcover hmono walks p)
    path

#print axioms hasMatchedCrossings_of_compactMove_aux

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseMatchedCrossingsSupply
