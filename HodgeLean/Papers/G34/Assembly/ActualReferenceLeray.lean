module

public import HodgeLean.Papers.G34.Assembly.LerayPinCells
public import HodgeLean.Papers.G34.Assembly.ActualReferenceGeo
public import HodgeLean.Foundations.Program.G34Native.Assembly.GermScale
public import HodgeLean.Foundations.Program.G34Native.Assembly.HperiodBasePoint
public import HodgeLean.Foundations.Program.G34Native.MarkedActualPeriodMarkNaturality
import all HodgeLean.Foundations.Program.G34Native.Assembly.PeriodMap

@[expose] public section

/-!
# Reference-level conjuncts at the choice-free and Leray slit pins (Leray chain D, unit R2)

- `hperiod_prym`: the `hperiod` text at the choice-free pin `G34PrymSlitDatum.prymSlitPin` with
  the curve marks `curvePeriodMarksPrym` (unit R1). Body of `actual_hperiod_of_laws` with the P3 law
  `saturationMark_transport`, the P4 law `actualPeriodMark_factorMark`, and `rfl` in place of
  `actual_reference_eq` (the reference of the root datum of `prymSlitPin` is the root plumbing
  reference by definition).
- `g34_actual_hperiod_leray`: `hperiod_pinTransfer` at `hperiod_prym`, i.e. the `hperiod` text at
  `slitComparisonPinLeray` with `curvePeriodMarksLeray`.
- `g34_hscale_unitGerm_leray`: the body of `g34_hscale_unitGerm` with `rfl` for the radius law.

The pins rest on F′2's definitional variation clause (`prymSlitData.variation := PrymVHS`), which
stands in for `lem:gm` (G34 v1.5 TeX l.467–474) until chain C supplies `gmFlatIso`.

Scope: claimed, these three statements at the actual family. Not claimed: the frame conjunct and
unipotence (unit R3) or any later unit, the sheaf clause of `lem:gm` (chain C).
Assembly instrument: assumes the listed premises; it is not evidence that they hold.
-/

noncomputable section

open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Program HodgeLean.Foundations.Program.G34Native
open HodgeLean.Foundations.Library.Hurwitz

namespace HodgeLean.Papers.G34.G34ActualReferenceLeray

open MarkedReferenceMeridianGeometry (CompactLift atAnchor)
open G34PrymSlitDatum (prymSlitPin)
open G34LerayPin (slitComparisonPinLeray prymFlatIsoLeray)
open G34LerayPinCells (curvePeriodMarksPrym curvePeriodMarksLeray)

local notation "hcoverActual" => MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
local notation "hmonoActual" => MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "walksActual" => printedCommonWindow_hasWalks hcoverActual hmonoActual
local notation "Periods" =>
  MarkedFullBasePrymTransport.periods hcoverActual hmonoActual walksActual
local notation "Cover" => MarkedCompactTotal.printedCommonWindowFamily hcoverActual hmonoActual
local notation "hCover" => MarkedActualPoweredBraid.actual_printed_configuration_covering
local notation "SDPrym" => MarkedPhiPoweredTransportSplit.rootData prymSlitPin.data
local notation "rootLeray" => MarkedPhiPoweredTransportSplit.rootData slitComparisonPinLeray.data

set_option maxHeartbeats 400000 in
/-- **`hperiod` at the choice-free slit pin**: the factor mark of the anchor reading of every
compact lift of the `j`-th meridian carries the reference lattice mark of `l` to that of the
inverse transport of `l` on the Prym periods, at `prymSlitPin` with `curvePeriodMarksPrym`. The
body of `actual_hperiod_of_laws` with the P3 and P4 laws and `rfl` for the reference law. The pin
rests on F′2's definitional variation clause, which stands in for `lem:gm` until chain C supplies
`gmFlatIso`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 first clause
(l.467–469, checked against source) read with §3.2 Lemma 3.3 and §8.1 Lemma 8.2;
`HperiodBasePoint.hperiod_of_selected`, `HperiodBasePoint.selected_hy`,
`MarkedFullBasePrymTransport.saturationMark_transport`,
`MarkedActualPeriodMarkNaturality.actualPeriodMark_factorMark`. -/
theorem hperiod_prym :
    ∀ (j : Fin 17) (lift : CompactLift Cover hCover j) l,
      curvePeriodMarksPrym.mark
        (atAnchor (SDPrym) prymSlitPin.radius_eq prymSlitPin.anchor_eq lift).val
        (atAnchor (SDPrym) prymSlitPin.radius_eq prymSlitPin.anchor_eq lift).property
        ((g34_phi_actual_reference_lattice_mark prymSlitPin) l) =
      (g34_phi_actual_reference_lattice_mark prymSlitPin)
        (((Periods).transport (FundamentalGroup.toPath (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦ (SDPrym).reference) j))))).symm l) :=
  fun j lift l ↦ HperiodBasePoint.hperiod_of_selected prymSlitPin
    (fun j E l ↦ MarkedActualPeriodMarkNaturality.actualPeriodMark_factorMark _ _ _ _ l _
      (HperiodBasePoint.selected_hy prymSlitPin rfl
        (fun path x ↦ MarkedFullBasePrymTransport.saturationMark_transport hcoverActual
          hmonoActual walksActual path x) j E l)) j lift l

set_option maxHeartbeats 400000 in
/-- **`hperiod` at the Leray slit pin**: the `hperiod` binder of
`g34_phi_reference_rational_return` at `slitPin := slitComparisonPinLeray`,
`curvePin := curvePeriodMarksLeray`, typed as at `g34_actual_hperiod_geo`; it is
`hperiod_pinTransfer` at `hperiod_prym`. The pin rests on F′2's definitional variation clause,
which stands in for `lem:gm` until chain C supplies `gmFlatIso`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.1 first clause
(l.467–469, checked against source) read with §3.2 Lemma 3.3 and §8.1 Lemma 8.2;
`G34ActualReferenceGeo.hperiod_pinTransfer`, `hperiod_prym`. -/
theorem g34_actual_hperiod_leray :
    ∀ (j : Fin 17) (lift : CompactLift Cover hCover j) l,
      curvePeriodMarksLeray.mark
        (atAnchor (rootLeray) slitComparisonPinLeray.radius_eq slitComparisonPinLeray.anchor_eq
          lift).val
        (atAnchor (rootLeray) slitComparisonPinLeray.radius_eq slitComparisonPinLeray.anchor_eq
          lift).property
        ((g34_phi_actual_reference_lattice_mark slitComparisonPinLeray) l) =
      (g34_phi_actual_reference_lattice_mark slitComparisonPinLeray)
        (((Periods).transport (FundamentalGroup.toPath (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (boundary_loop (fun _ ↦ (rootLeray).reference) j))))).symm l) :=
  G34ActualReferenceGeo.hperiod_pinTransfer prymSlitPin prymFlatIsoLeray curvePeriodMarksPrym
    hperiod_prym

set_option maxHeartbeats 400000 in
/-- **`hscale` at the Leray slit pin**: on the retained slit patch inside the unit germ, dividing
by the radius of the root datum of `slitComparisonPinLeray` lands in the punctured unit polydisc
(that radius is `markedRootPlumbingRadius = 1` by definition). The pin rests on F′2's definitional
variation clause, which stands in for `lem:gm` until chain C supplies `gmFlatIso`.
Source: G34 v1.5 (`weil-qsqrt3-v1.5.tex`), §8.1, Lemma 8.2 and
Appendix A (the root plumbing radius, as cited at `g34_hscale_unitGerm`); the body of
`g34_hscale_unitGerm`. -/
theorem g34_hscale_unitGerm_leray (u : Fin 17 → ℂ)
    (hu : u ∈ (marked_smoothing_domain retainedSmoothingW : Set (Fin 17 → ℂ)) ∩
      (g34UnitGerm : Set (Fin 17 → ℂ))) :
    (fun j ↦ u j / ((rootLeray).radius : ℂ)) ∈ boundary_punctured 17 := by
  have hr : (rootLeray).radius = markedRootPlumbingRadius := rfl
  rw [hr]
  have hball : ‖u‖ < 1 := mem_ball_zero_iff.mp hu.2
  intro j
  have hre : 0 < (u j).re := hu.1.2 j
  have hnorm : ‖u j‖ < 1 := lt_of_le_of_lt (norm_le_pi_norm u j) hball
  have hne : u j ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hre
    exact lt_irrefl 0 hre
  change 0 < ‖u j / ((markedRootPlumbingRadius : ℝ) : ℂ)‖ ∧
    ‖u j / ((markedRootPlumbingRadius : ℝ) : ℂ)‖ < 1
  rw [show markedRootPlumbingRadius = 1 from rfl, Complex.ofReal_one, div_one]
  exact ⟨norm_pos_iff.mpr hne, hnorm⟩

end HodgeLean.Papers.G34.G34ActualReferenceLeray

#print axioms HodgeLean.Papers.G34.G34ActualReferenceLeray.hperiod_prym
#print axioms HodgeLean.Papers.G34.G34ActualReferenceLeray.g34_actual_hperiod_leray
#print axioms HodgeLean.Papers.G34.G34ActualReferenceLeray.g34_hscale_unitGerm_leray
