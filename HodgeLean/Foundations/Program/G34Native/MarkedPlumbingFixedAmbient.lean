module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingFixedAmbientProofs

/-! Implication from the actual compact continuation and its positive slit identification
to the integral operator laws at the Prym assembly's marking. -/

noncomputable section

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native

open MarkedCompactTotal (printed_fibre_monodromy_agreement_actual)
open MarkedFullBaseGlobalSheet (centreCover global_projection_isCoveringMap)
open MarkedPrintedBaseComparison (fullBasePeriods)
open MarkedPrintedUnitSlit (point select)
open MarkedFullBasePrymTransport (slitAmbientMark)

local notation "actualCover" => global_projection_isCoveringMap
local notation "actualMonodromy" => printed_fibre_monodromy_agreement_actual
local notation "actualWalks" => (printedCommonWindow_hasWalks actualCover actualMonodromy)
local notation "actualPeriods" => (fullBasePeriods actualCover actualMonodromy actualWalks)
local notation "actualMark" => (slitAmbientMark actualCover actualMonodromy actualWalks)
local notation "Printed" => markedPrintedGeometricPrymFamily

set_option maxHeartbeats 400000 in
/-- The fixed slit marking witnesses agreement for the same pair of actual operators.
Source: B. Severn, weil-qsqrt3 v1.5 §3.2, Definition 3.2 and proof of Lemma 3.3
(checked against source), for the integral numerator and flat-action rationale.
This unit-base statement is an existing Lean consumer contract.
For the paper's local Kummer setting (v1.5 §8.1, Lemma 8.2), see the existing
radius-indexed `marked_period_operators_actual r hr0 hr1` with witnesses on
`rootPolydisc 17 r` and transport along `path.map i`. -/
public theorem markedPlumbing_actual_slitOperatorAgreement_fixedAmbient
    (a j : ∀ b, Module.End ℤ ((actualPeriods).fiber b))
    (h : MarkedPlumbingL1Defs.SlitOperatorAgreement
      (markedPlumbingSlitIndex markedRootPlumbingExponent marked_root_transported_exponent_pos)
      markedRootPlumbingRadius (marked_root_plumbing_radius_mem markedRootPlumbingExponent)
      actualPeriods (fun b ↦ curvePeriodLinearAction (centreCover b)) a j) :
    let M := actualMark
    (∀ b hb g x, M b hb (curvePeriodLinearAction (centreCover b) g x) =
      curvePeriodAction ((Printed).cover (select (point b hb))) g (M b hb x)) ∧
      (∀ b hb x, M b hb (a b x) =
        b4_groupEnd ℂ ((Printed).factor (select (point b hb))).coefficient (M b hb x)) ∧
      (∀ b hb x, M b hb (j b x) =
        b4_groupEnd ℂ ((Printed).factor (select (point b hb))).quadratic_coefficient (M b hb x)) :=
  MarkedPlumbingFixedAmbientProofs.markedPlumbing_actual_slitOperatorAgreement_fixedAmbient_aux a j h

set_option maxHeartbeats 400000 in
/-- The actual compact period system supplies all five laws at the fixed slit marking.
Source: B. Severn, weil-qsqrt3 v1.5 §3.2, Definition 3.2 and proof of Lemma 3.3
(checked against source), for the integral numerator and flat-action rationale.
This unit-base statement is an existing Lean consumer contract.
For the paper's local Kummer setting (v1.5 §8.1, Lemma 8.2), see the existing
radius-indexed `marked_period_operators_actual r hr0 hr1` with witnesses on
`rootPolydisc 17 r` and transport along `path.map i`. -/
public theorem markedPlumbing_actual_periodOperators_fixedAmbient :
    let L := actualPeriods
    let M := actualMark
    ∃ a j : ∀ b, Module.End ℤ (L.fiber b),
      (∀ {b c} (path : Path.Homotopic.Quotient b c) (x : L.fiber b),
        L.transport path (a b x) = a c (L.transport path x)) ∧
      (∀ {b c} (path : Path.Homotopic.Quotient b c) (x : L.fiber b),
        L.transport path (j b x) = j c (L.transport path x)) ∧
      (∀ b x, a b (j b x) = j b (a b x)) ∧
      (∀ b hb x, M b hb (a b x) =
        b4_groupEnd ℂ ((Printed).factor (select (point b hb))).coefficient (M b hb x)) ∧
      (∀ b hb x, M b hb (j b x) =
        b4_groupEnd ℂ ((Printed).factor (select (point b hb))).quadratic_coefficient (M b hb x)) :=
  MarkedPlumbingFixedAmbientProofs.markedPlumbing_actual_periodOperators_fixedAmbient_aux

#print axioms markedPlumbing_actual_slitOperatorAgreement_fixedAmbient
#print axioms markedPlumbing_actual_periodOperators_fixedAmbient

end HodgeLean.Foundations.Program.G34Native
