module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBasePrymTransportDefs

import HodgeLean.Foundations.Program.G34Native.MarkedReferencePrymMotionDefs

public section

noncomputable section

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBasePrymTransport

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)
open MarkedPrintedBaseComparison (fullBaseIndex fullBasePeriods)

set_option maxHeartbeats 400000 in
theorem numerator_transport_aux
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)))
    {b c : boundary_punctured 17} (path : Path.Homotopic.Quotient b c)
    (x : (fullBasePeriods hcover hmono walks).fiber b) :
    let L := fullBasePeriods hcover hmono walks
    L.transport path (numerator hcover hmono walks b x) =
      numerator hcover hmono walks c (L.transport path x) := by
  let F := printedCommonWindowFamily hcover hmono
  let C := markedPrintedGeometricPrymFamily.cover (fullBaseIndex b)
  let D := markedPrintedGeometricPrymFamily.cover (fullBaseIndex c)
  let E : C.C ≃ₜ D.C := compactMove F walks path
  let a := (markedPrintedGeometricPrymFamily.factor (fullBaseIndex b)).coefficient
  let a' := (markedPrintedGeometricPrymFamily.factor (fullBaseIndex c)).coefficient
  have hcoeff : a = a' :=
    (markedPrintedGeometricPrymFamily.coefficient_fixed (fullBaseIndex b)).trans
      (markedPrintedGeometricPrymFamily.coefficient_fixed (fullBaseIndex c)).symm
  let P := retainedCoverPeriodMark (C := C) (D := D) E
  change P (b4_groupEnd ℂ a x) = b4_groupEnd ℂ a' (P x)
  calc
    P (b4_groupEnd ℂ a x) = b4_groupEnd ℂ a (P x) :=
      MarkedReferencePrymMotion.periodGroupEnd E
        ((compactMove_continuation_laws F walks).2.2 path) a x
    _ = b4_groupEnd ℂ a' (P x) :=
      congrArg (fun coefficient ↦ b4_groupEnd ℂ coefficient (P x)) hcoeff

#print axioms numerator_transport_aux

end HodgeLean.Foundations.Program.G34Native.MarkedFullBasePrymTransport
