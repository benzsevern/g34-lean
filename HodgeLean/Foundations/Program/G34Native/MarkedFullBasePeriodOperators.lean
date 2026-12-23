module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedFullBasePeriodOperatorsProofs
public import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreMonodromy
public import HodgeLean.Foundations.Program.G34Native.PrintedCommonWindowWalks

/-! Implication from the printed common-window compact move to the deck comparison
and the two marked period operators. -/

public section

noncomputable section

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native.MarkedFullBasePeriodOperators

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)
open MarkedFullBaseGlobalSheet (centreCover)
open MarkedPrintedBaseComparison (fullBasePeriods)
open MarkedFullBasePrymTransport (slitAmbientMark)
open MarkedPrintedUnitSlit (point select)

local notation "Printed" => markedPrintedGeometricPrymFamily

set_option maxHeartbeats 400000 in
/-- The actual compact continuation is deck-flat and its slit marking intertwines the deck actions.
Source: `curvePeriodContinuation_flat`, `compactMove_continuation_laws` and
`MarkedPrintedBaseComparison.fullBaseIndex_eq_slit`. -/
theorem flatDeckAndSlitMark
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono))) :
    let L := fullBasePeriods hcover hmono walks
    let M := slitAmbientMark hcover hmono walks
    (∀ {b c} (path : Path.Homotopic.Quotient b c) (g : PrintedReflectionGroup)
      (x : L.fiber b),
      L.transport path (curvePeriodLinearAction (centreCover b) g x) =
        curvePeriodLinearAction (centreCover c) g (L.transport path x)) ∧
    (∀ b hb g x, M b hb (curvePeriodLinearAction (centreCover b) g x) =
      curvePeriodAction ((Printed).cover (select (point b hb))) g (M b hb x)) :=
  flatDeckAndSlitMark_aux hcover hmono walks

set_option maxHeartbeats 400000 in
example
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono))) :
    let L := fullBasePeriods hcover hmono walks
    let M := slitAmbientMark hcover hmono walks
    (∀ {b c} (path : Path.Homotopic.Quotient b c) (g : PrintedReflectionGroup)
      (x : L.fiber b),
      L.transport path (curvePeriodLinearAction (centreCover b) g x) =
        curvePeriodLinearAction (centreCover c) g (L.transport path x)) ∧
    (∀ b hb g x, M b hb (curvePeriodLinearAction (centreCover b) g x) =
      curvePeriodAction ((Printed).cover (select (point b hb))) g (M b hb x)) :=
  flatDeckAndSlitMark hcover hmono walks

#print axioms flatDeckAndSlitMark

section

local notation "actualCover" => MarkedFullBaseGlobalSheet.global_projection_isCoveringMap
local notation "actualMonodromy" => MarkedCompactTotal.printed_fibre_monodromy_agreement_actual
local notation "actualWalks" => (printedCommonWindow_hasWalks actualCover actualMonodromy)

set_option maxHeartbeats 400000 in
/-- The `hequiv` projection of `flatDeckAndSlitMark` at the actual cover and monodromy.
Source: G34 v1.5 §3.2, Definition 3.2 and Lemmas 3.3–3.4, on the marked continuation
of §8.1 (checked against source). -/
theorem e4_flat_hequiv_actual :
    let ambient := slitAmbientMark actualCover actualMonodromy actualWalks
    let ρ := fun b ↦ curvePeriodLinearAction (centreCover b)
    ∀ b hb g x, ambient b hb (ρ b g x) =
      curvePeriodAction
        ((Printed).cover (select ⟨fun k ↦ (markedRootPlumbingRadius : ℂ) * b.val k,
          (point b hb).property⟩)) g (ambient b hb x) :=
  (flatDeckAndSlitMark actualCover actualMonodromy actualWalks).2

set_option maxHeartbeats 400000 in
example :
    let ambient := slitAmbientMark actualCover actualMonodromy actualWalks
    let ρ := fun b ↦ curvePeriodLinearAction (centreCover b)
    ∀ b hb g x, ambient b hb (ρ b g x) =
      curvePeriodAction
        ((Printed).cover (select ⟨fun k ↦ (markedRootPlumbingRadius : ℂ) * b.val k,
          (point b hb).property⟩)) g (ambient b hb x) :=
  e4_flat_hequiv_actual

end

set_option maxHeartbeats 400000 in
/-- The period consumer supplies one pair with both transport laws, commutation and both slit evaluations.
Source: `flatDeckAndSlitMark` and `marked_period_operators_of_flat_action`. -/
theorem slitOperators
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono))) :
    let L := fullBasePeriods hcover hmono walks
    let M := slitAmbientMark hcover hmono walks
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
  slitOperators_aux hcover hmono walks

set_option maxHeartbeats 400000 in
example
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement)
    (walks : HasWalks (compactDeck (printedCommonWindowFamily hcover hmono))) :
    let L := fullBasePeriods hcover hmono walks
    let M := slitAmbientMark hcover hmono walks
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
  slitOperators hcover hmono walks

#print axioms slitOperators

set_option maxHeartbeats 400000 in
/-- The printed quadratic numerator evaluates nontrivially and squares to minus three on a nonzero period.
Source: `GeometricPrymFamily.rank` and `CurveFactorData.quadratic_sq`. -/
theorem slitQuadraticEvaluation
    (k : PrintedCoverIndex) :
    let D := (Printed).cover k
    let J := b4_groupEnd ℂ (C := D.C) ((Printed).factor k).quadratic_coefficient
    ∃ y : b3_periodLattice ℂ D.C, y ≠ 0 ∧ J y ≠ 0 ∧ J y ≠ y ∧
      J (J y) = (-3 : ℤ) • y :=
  slitQuadraticEvaluation_aux k

set_option maxHeartbeats 400000 in
example
    (k : PrintedCoverIndex) :
    let D := (Printed).cover k
    let J := b4_groupEnd ℂ (C := D.C) ((Printed).factor k).quadratic_coefficient
    ∃ y : b3_periodLattice ℂ D.C, y ≠ 0 ∧ J y ≠ 0 ∧ J y ≠ y ∧
      J (J y) = (-3 : ℤ) • y :=
  slitQuadraticEvaluation k

#print axioms slitQuadraticEvaluation

end HodgeLean.Foundations.Program.G34Native.MarkedFullBasePeriodOperators
