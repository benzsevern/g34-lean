module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseAmbientFlatProofs

/-! Implication from matched crossings in compact transport to preservation of the
actual full-base ambient period pairing. -/

noncomputable section

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.CompactChartContinuation
open scoped Manifold ContDiff

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBaseAmbientFlat

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)
open MarkedPrintedBaseComparison (fullBaseIndex fullBasePeriods)

local notation "Base" => boundary_punctured 17
local notation "D" => MarkedFullBaseGlobalSheet.centreCover

set_option maxHeartbeats 400000 in
/-- The actual full-base transport preserves the ambient pairing given matched crossings.
Source: `CommonPrymVariation.curvePeriod_flat_of_transverseIntersection` and
`compactMove_continuation_laws`. -/
public theorem flat_of_matchedCrossings
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (hgeom : HasMatchedCrossings hcover hmono walks) :
    let L := fullBasePeriods hcover hmono walks
    let Q := CommonPrymVariation.form fullBaseIndex
    ∀ (b c : Base) (path : Path.Homotopic.Quotient b c) (x y : L.fiber b),
      Q c (L.transport path x) (L.transport path y) = Q b x y :=
  flat_of_matchedCrossings_aux hcover hmono walks hgeom

set_option maxHeartbeats 400000 in
example
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    (hgeom : HasMatchedCrossings hcover hmono walks) :
    let L := fullBasePeriods hcover hmono walks
    let Q := CommonPrymVariation.form fullBaseIndex
    ∀ (b c : Base) (path : Path.Homotopic.Quotient b c) (x y : L.fiber b),
      Q c (L.transport path x) (L.transport path y) = Q b x y :=
  flat_of_matchedCrossings hcover hmono walks hgeom

end HodgeLean.Foundations.Program.G34Native.MarkedFullBaseAmbientFlat
