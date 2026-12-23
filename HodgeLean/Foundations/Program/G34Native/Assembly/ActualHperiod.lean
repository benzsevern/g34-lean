module

public import HodgeLean.Foundations.Program.G34Native.Assembly.HperiodBasePoint
public import HodgeLean.Foundations.Program.G34Native.MarkedActualPeriodMarkNaturality

/-! # U0 step P6: the `hperiod` binder at the chosen pins

The `hperiod` binder of `g34_actual_theoremA_of_premises` (and of the PeriodMap
consumers) at `slitPin := G34ActualPins.slitComparison`,
`curvePin := G34ActualPins.curvePeriodMarks`: the factor mark of the anchor reading of a compact
lift of the `j`-th meridian, applied to the reference lattice mark of `l`, is the reference
lattice mark of the inverse transport of `l` along the based meridian.

It is `HperiodBasePoint.actual_hperiod_of_laws` (U0 step P5: base point and casts, with the
inverse E4 bridge of step P2 inside) applied to the saturated transport law
`MarkedFullBasePrymTransport.saturationMark_transport` (step P3) and the naturality of the actual
period mark `MarkedActualPeriodMarkNaturality.actualPeriodMark_factorMark` (step P4).
Assembly instrument: supplies one premise of the assembly; it is not evidence for the others. -/

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Library.Hurwitz
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native

open MarkedReferencePrymEndpoint (boundaryAnchor)
open MarkedReferenceMeridianGeometry (CompactLift atAnchor)

local notation "ActualSlitData" =>
  MarkedPhiPoweredTransportSplit.rootData G34ActualPins.slitComparison.data
local notation "ActualSlitPeriods" => MarkedFullBasePrymTransport.periods
  MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
  MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
  (printedCommonWindow_hasWalks MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
    MarkedCompactTotal.printed_fibre_monodromy_agreement_actual)
local notation "ActualCover" => MarkedCompactTotal.printedCommonWindowFamily
  MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
  MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "hActualCover" => MarkedActualPoweredBraid.actual_printed_configuration_covering

set_option maxHeartbeats 400000 in
/-- U0 step P6 (PHI-3 at the chosen pins): the `hperiod` binder of
`g34_actual_theoremA_of_premises` at `slitPin := G34ActualPins.slitComparison`,
`curvePin := G34ActualPins.curvePeriodMarks`, typed as there. The factor mark of the anchor
reading of a compact lift of the `j`-th meridian carries the reference lattice mark of `l` to the
reference lattice mark of the inverse transport of `l` along the based `j`-th meridian.
Source: G34 v1.5, §8.1, Lemma 8.1 (first half: the monodromy of the family's period local system
is the action of the lifted braid on the cover; checked against source), through
`HperiodBasePoint.actual_hperiod_of_laws` (P5, with P2
`g34_e4_fullBase_period_inverse_transport_eq_compactLift`),
`MarkedFullBasePrymTransport.saturationMark_transport` (P3) and
`MarkedActualPeriodMarkNaturality.actualPeriodMark_factorMark` (P4). -/
theorem g34_phi_actual_hperiod :
    ∀ (j : Fin 17) (lift : CompactLift ActualCover hActualCover j) l,
      G34ActualPins.curvePeriodMarks.mark
        (atAnchor ActualSlitData G34ActualPins.slitComparison.radius_eq
          G34ActualPins.slitComparison.anchor_eq lift).val
        (atAnchor ActualSlitData G34ActualPins.slitComparison.radius_eq
          G34ActualPins.slitComparison.anchor_eq lift).property
        ((g34_phi_actual_reference_lattice_mark G34ActualPins.slitComparison) l) =
      (g34_phi_actual_reference_lattice_mark G34ActualPins.slitComparison)
        (((ActualSlitPeriods).transport (FundamentalGroup.toPath (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk
            (boundary_loop (fun _ ↦ (ActualSlitData).reference) j))))).symm l) :=
  HperiodBasePoint.actual_hperiod_of_laws
    (fun path x ↦ MarkedFullBasePrymTransport.saturationMark_transport _ _ _ path x)
    (fun b hb e he y y' hy ↦
      MarkedActualPeriodMarkNaturality.actualPeriodMark_factorMark b hb e he y y' hy)

#print axioms g34_phi_actual_hperiod

end HodgeLean.Foundations.Program.G34Native
