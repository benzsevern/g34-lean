module

public import HodgeLean.Papers.G34.Assembly.ActualPinsGeoCells
public import HodgeLean.Foundations.Program.G34Native.Assembly.ActualHperiod
public import HodgeLean.Foundations.Program.G34Native.Assembly.GermScale
public import HodgeLean.Foundations.Program.G34Native.Assembly.HperiodBasePoint
import all HodgeLean.Foundations.Program.G34Native.Assembly.PeriodMap

@[expose] public section

/-!
# Reference-level conjuncts at the geometric slit pin (Leray chain S, unit G5b)

The `hperiod`, `hscale` and reference conjuncts of the final read the slit pin only through its
root reference, radius and anchor (`atAnchor D hr href`, the selected cover index, the reference
lattice mark, the based meridian at `D.reference`) and the curve marks. `pinTransfer` and
`curvePinTransfer` copy all of these (`pinTransfer_reference`, `index_pinTransfer`,
`curvePinTransfer_mark` are `rfl`), so each conjunct moves to the carried pin unchanged:

- `hperiod_pinTransfer P Φ c`: the `hperiod` text at `P`, `c` gives the `hperiod` text at
  `pinTransfer P Φ`, `curvePinTransfer P Φ c` (the hypothesis itself, by `show`).
- `g34_actual_hperiod_geo`: `hperiod_pinTransfer` at `g34_phi_actual_hperiod`, i.e. at
  `slitComparisonPinGeo`, `curvePeriodMarksGeo`.
- `g34_hscale_unitGerm_geo` (radius copied) and `actual_reference_eq_geo` (reference copied).

Scope: these three conjuncts at the new pins. No transport is moved here: the text never reads the
local system of the pin, only the period local system `MarkedFullBasePrymTransport.periods`, which
does not depend on the pin. Not claimed: the frame conjunct and unipotence (unit G5c) or any later
unit. The old pins and every file that names them are unchanged. Assembly instrument: assumes the
listed premises.
-/

noncomputable section

open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Program HodgeLean.Foundations.Program.G34Native
open HodgeLean.Foundations.Library.Hurwitz

namespace HodgeLean.Papers.G34.G34ActualReferenceGeo

open G34ActualPinsGeo G34ActualPinsGeoCells
open MarkedReferenceMeridianGeometry (CompactLift atAnchor)

local notation "Periods" => MarkedFullBasePrymTransport.periods
  MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
  MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
  (printedCommonWindow_hasWalks MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
    MarkedCompactTotal.printed_fibre_monodromy_agreement_actual)
local notation "Cover" => MarkedCompactTotal.printedCommonWindowFamily
  MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
  MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "hCover" => MarkedActualPoweredBraid.actual_printed_configuration_covering
local notation "rootGeo" => MarkedPhiPoweredTransportSplit.rootData slitComparisonPinGeo.data

set_option maxHeartbeats 400000 in
/-- **The `hperiod` text moves along `pinTransfer`.** If the factor mark of the anchor reading of
every compact lift carries the reference lattice mark of `P` to the inverse meridian transport of
the period local system at `P`, the same holds at `pinTransfer P Φ` with the marks
`curvePinTransfer P Φ c`: every term of the text (the anchor reading, the selected index, the
reference lattice mark, the meridian based at the reference) reads only the reference, radius and
anchor of the root datum and the curve marks, which the carried pins copy.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 (the
monodromy statement typed as the `hperiod` binder of `g34_phi_reference_rational_return`, as cited
at `g34_phi_actual_hperiod`); definitions of `pinTransfer`, `dataTransfer`, `curvePinTransfer`. -/
theorem hperiod_pinTransfer (P : G34SlitComparisonPin)
    {L' : d1_LocalSystem (boundary_punctured 17)}
    (Φ : L'.FlatIso (MarkedPhiPoweredTransportSplit.rootData P.data).variation.L)
    (c : G34CurvePeriodMarkPin P)
    (h : ∀ (j : Fin 17) (lift : CompactLift Cover hCover j) l,
      c.mark
        (atAnchor (MarkedPhiPoweredTransportSplit.rootData P.data) P.radius_eq P.anchor_eq lift).val
        (atAnchor (MarkedPhiPoweredTransportSplit.rootData P.data) P.radius_eq P.anchor_eq
          lift).property
        ((g34_phi_actual_reference_lattice_mark P) l) =
      (g34_phi_actual_reference_lattice_mark P)
        (((Periods).transport (FundamentalGroup.toPath (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (boundary_loop
            (fun _ ↦ (MarkedPhiPoweredTransportSplit.rootData P.data).reference) j))))).symm l)) :
    ∀ (j : Fin 17) (lift : CompactLift Cover hCover j) l,
      (curvePinTransfer P Φ c).mark
        (atAnchor (MarkedPhiPoweredTransportSplit.rootData (pinTransfer P Φ).data)
          (pinTransfer P Φ).radius_eq (pinTransfer P Φ).anchor_eq lift).val
        (atAnchor (MarkedPhiPoweredTransportSplit.rootData (pinTransfer P Φ).data)
          (pinTransfer P Φ).radius_eq (pinTransfer P Φ).anchor_eq lift).property
        ((g34_phi_actual_reference_lattice_mark (pinTransfer P Φ)) l) =
      (g34_phi_actual_reference_lattice_mark (pinTransfer P Φ))
        (((Periods).transport (FundamentalGroup.toPath (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (boundary_loop
            (fun _ ↦ (MarkedPhiPoweredTransportSplit.rootData (pinTransfer P Φ).data).reference)
              j))))).symm l) :=
  h

set_option maxHeartbeats 400000 in
/-- **`hperiod` at the geometric slit pin**: the `hperiod` binder of
`g34_phi_reference_rational_return` at `slitPin := slitComparisonPinGeo`,
`curvePin := curvePeriodMarksGeo`, typed as there.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 (as cited at
`g34_phi_actual_hperiod`); `hperiod_pinTransfer`, `g34_phi_actual_hperiod`. -/
theorem g34_actual_hperiod_geo :
    ∀ (j : Fin 17) (lift : CompactLift Cover hCover j) l,
      curvePeriodMarksGeo.mark
        (atAnchor (rootGeo) slitComparisonPinGeo.radius_eq slitComparisonPinGeo.anchor_eq lift).val
        (atAnchor (rootGeo) slitComparisonPinGeo.radius_eq slitComparisonPinGeo.anchor_eq
          lift).property
        ((g34_phi_actual_reference_lattice_mark slitComparisonPinGeo) l) =
      (g34_phi_actual_reference_lattice_mark slitComparisonPinGeo)
        (((Periods).transport (FundamentalGroup.toPath (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦ (rootGeo).reference) j))))).symm l) :=
  hperiod_pinTransfer _ _ _ g34_phi_actual_hperiod

set_option maxHeartbeats 400000 in
/-- **`hscale` at the geometric slit pin**: on the retained slit patch inside the unit germ,
dividing by the radius of the geometric root datum lands in the punctured unit polydisc (the
radius is copied from the chosen pin by `pinTransfer`).
Source: G34 v1.5 (weil-qsqrt3-v1.5), §8.1, Lemma 8.2 and Appendix A (the root plumbing radius,
as cited at `g34_hscale_unitGerm`); `g34_hscale_unitGerm`, `pinTransfer`. -/
theorem g34_hscale_unitGerm_geo (u : Fin 17 → ℂ)
    (hu : u ∈ (marked_smoothing_domain retainedSmoothingW : Set (Fin 17 → ℂ)) ∩
      (g34UnitGerm : Set (Fin 17 → ℂ))) :
    (fun j ↦ u j / ((rootGeo).radius : ℂ)) ∈ boundary_punctured 17 :=
  g34_hscale_unitGerm u hu

set_option maxHeartbeats 400000 in
/-- **The reference point of the geometric slit pin is the root plumbing reference `i`** (the
reference is copied from the chosen pin by `pinTransfer`).
Source: G34 v1.5 (weil-qsqrt3-v1.5), §8.1, Lemma 8.2 (the reference point of the plumbing, as
cited at `HperiodBasePoint.actual_reference_eq`); `pinTransfer_reference`. -/
theorem actual_reference_eq_geo : (rootGeo).reference = markedRootPlumbingReference :=
  HperiodBasePoint.actual_reference_eq

example : (rootGeo).reference = UpperHalfPlane.I := actual_reference_eq_geo.trans rfl

end HodgeLean.Papers.G34.G34ActualReferenceGeo

#print axioms HodgeLean.Papers.G34.G34ActualReferenceGeo.hperiod_pinTransfer
#print axioms HodgeLean.Papers.G34.G34ActualReferenceGeo.g34_actual_hperiod_geo
#print axioms HodgeLean.Papers.G34.G34ActualReferenceGeo.g34_hscale_unitGerm_geo
#print axioms HodgeLean.Papers.G34.G34ActualReferenceGeo.actual_reference_eq_geo
