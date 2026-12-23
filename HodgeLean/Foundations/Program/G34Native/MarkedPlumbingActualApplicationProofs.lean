module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPrintedBaseComparisonDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingL1Defs
public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingActualBoundary
public import HodgeLean.Foundations.Program.G34Native.MarkedCompactFibreMonodromy
public import HodgeLean.Foundations.Program.G34Native.CurvePeriodContinuationChecks

noncomputable section

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native.MarkedPlumbingActualApplicationProofs

open MarkedCompactTotal (printed_fibre_monodromy_agreement_actual printedCommonWindowFamily)
open MarkedFullBaseGlobalSheet (centreCover global_projection_isCoveringMap)
open MarkedPrintedBaseComparison (fullBasePeriods)

local notation "actualCover" => global_projection_isCoveringMap
local notation "actualMonodromy" => printed_fibre_monodromy_agreement_actual
local notation "actualWalks" => (printedCommonWindow_hasWalks actualCover actualMonodromy)
local notation "actualPeriods" => (fullBasePeriods actualCover actualMonodromy actualWalks)

set_option maxHeartbeats 400000 in
public theorem markedPlumbing_compactPeriodOperators_of_slitIdentification_aux
    (hiso : ∀ b hb,
      let F := markedPlumbingTransportedFamily markedRootPlumbingExponent
        marked_root_transported_exponent_pos
        ⟨_, marked_root_plumbing_radius_mem markedRootPlumbingExponent b hb⟩
      ∃ A : (centreCover b).C ≃ₜ F.C,
        (∀ x, F.map (A x) = (centreCover b).map x) ∧
        (∀ (g : PrintedReflectionGroup) x, A (g • x) = g • A x))
    (P : ∀ b, b6m_H1 (centreCover b).C ≃ₗ[ℤ] b3_periodLattice ℂ (centreCover b).C)
    (hP : ∀ b (γ : b3_SmoothLoop ℂ (centreCover b).C),
      P b (b6m_loopClass (centreCover b).C γ) = b3_latticePeriod ℂ (centreCover b).C γ) :
    let F := printedCommonWindowFamily actualCover actualMonodromy
    let move := @compactMove F actualWalks
    let laws := markedPlumbingActualBoundary_endpointLaws actualMonodromy
    let L := curvePeriodContinuation centreCover P move laws.1 laws.2.1
    ∃ a j : ∀ b, Module.End ℤ (L.fiber b),
      (∀ {b c} (path : Path.Homotopic.Quotient b c) (x : L.fiber b),
        L.transport path (a b x) = a c (L.transport path x)) ∧
      (∀ {b c} (path : Path.Homotopic.Quotient b c) (x : L.fiber b),
        L.transport path (j b x) = j c (L.transport path x)) ∧
      (∀ b x, a b (j b x) = j b (a b x)) ∧
      MarkedPlumbingL1Defs.SlitOperatorAgreement
        (markedPlumbingSlitIndex markedRootPlumbingExponent marked_root_transported_exponent_pos)
        markedRootPlumbingRadius (marked_root_plumbing_radius_mem markedRootPlumbingExponent) L
        (fun b ↦ curvePeriodLinearAction (centreCover b)) a j :=
  let F := printedCommonWindowFamily actualCover actualMonodromy
  let move := @compactMove F actualWalks
  let laws := markedPlumbingActualBoundary_endpointLaws actualMonodromy
  markedPlumbing_periodOperators_of_slitIdentification markedRootPlumbingExponent
    marked_root_transported_exponent_pos markedRootPlumbingRadius
    (marked_root_plumbing_radius_mem markedRootPlumbingExponent) centreCover
    hiso P hP move laws.1 (fun p q z ↦ laws.2.1 p q z) (fun p g x ↦ laws.2.2 p g x)
    MarkedPlumbingL1Defs.compactContinuationAgreement_actual

#print axioms markedPlumbing_compactPeriodOperators_of_slitIdentification_aux

set_option maxHeartbeats 400000 in
public theorem markedPlumbing_actual_periodOperators_aux :
    let L := actualPeriods
    ∃ a j : ∀ b, Module.End ℤ (L.fiber b),
      (∀ {b c} (path : Path.Homotopic.Quotient b c) (x : L.fiber b),
        L.transport path (a b x) = a c (L.transport path x)) ∧
      (∀ {b c} (path : Path.Homotopic.Quotient b c) (x : L.fiber b),
        L.transport path (j b x) = j c (L.transport path x)) ∧
      (∀ b x, a b (j b x) = j b (a b x)) ∧
      MarkedPlumbingL1Defs.SlitOperatorAgreement
        (markedPlumbingSlitIndex markedRootPlumbingExponent marked_root_transported_exponent_pos)
        markedRootPlumbingRadius (marked_root_plumbing_radius_mem markedRootPlumbingExponent) L
        (fun b ↦ curvePeriodLinearAction (centreCover b)) a j :=
  markedPlumbing_compactPeriodOperators_of_slitIdentification_aux
    markedPlumbingActualBoundary_slitIdentification
    (fun b ↦ CommonPrymVariation.periodMark (centreCover b))
    (fun b γ ↦ CommonPrymVariation.periodMark_loopClass (centreCover b) γ)

#print axioms markedPlumbing_actual_periodOperators_aux

set_option maxHeartbeats 400000 in
public theorem marked_actual_plumbing_consumer_check_aux :
    let L := actualPeriods
    ∃ a j : ∀ b, Module.End ℤ (L.fiber b),
      (∀ {b c} (path : Path.Homotopic.Quotient b c) (x : L.fiber b),
        L.transport path (a b x) = a c (L.transport path x)) ∧
      (∀ {b c} (path : Path.Homotopic.Quotient b c) (x : L.fiber b),
        L.transport path (j b x) = j c (L.transport path x)) ∧
      (∀ b x, a b (j b x) = j b (a b x)) ∧
      MarkedPlumbingL1Defs.SlitOperatorAgreement
        (markedPlumbingSlitIndex markedRootPlumbingExponent marked_root_transported_exponent_pos)
        markedRootPlumbingRadius (marked_root_plumbing_radius_mem markedRootPlumbingExponent) L
        (fun b ↦ curvePeriodLinearAction (centreCover b)) a j :=
  markedPlumbing_actual_periodOperators_aux

#print axioms marked_actual_plumbing_consumer_check_aux

end HodgeLean.Foundations.Program.G34Native.MarkedPlumbingActualApplicationProofs
