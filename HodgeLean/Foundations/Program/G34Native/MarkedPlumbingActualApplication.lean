module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingActualApplicationProofs

/-! Implication from actual compact continuation and radius-one slit identification
to the two flat integral period operators. -/

noncomputable section

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native

open MarkedCompactTotal (printed_fibre_monodromy_agreement_actual printedCommonWindowFamily)
open MarkedFullBaseGlobalSheet (centreCover global_projection_isCoveringMap)
open MarkedPrintedBaseComparison (fullBasePeriods)

local notation "actualCover" => global_projection_isCoveringMap
local notation "actualMonodromy" => printed_fibre_monodromy_agreement_actual
local notation "actualWalks" => (printedCommonWindow_hasWalks actualCover actualMonodromy)
local notation "actualPeriods" => (fullBasePeriods actualCover actualMonodromy actualWalks)

set_option maxHeartbeats 400000 in
/-- Slit identifications give both flat operators for the printed compact continuation.
Source: B. Severn, weil-qsqrt3 v1.5 §3.2, Definition 3.2 and Lemma 3.3,
and §8.1, Lemma 8.1 (TeX lines 185–204 and 467–473, checked against source).
The fixed unit-base statement is a Lean consumer contract. -/
public theorem markedPlumbing_compactPeriodOperators_of_slitIdentification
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
  MarkedPlumbingActualApplicationProofs.markedPlumbing_compactPeriodOperators_of_slitIdentification_aux
    hiso P hP

namespace MarkedFullBasePeriodOperators

set_option maxHeartbeats 400000 in
/-- The actual plumbing consumer identifies both operators on the printed slit.
Source: G34 v1.5 §3.2, Definition 3.2 and Lemma 3.3, and §8.1, Lemma 8.1
(checked against source). -/
public theorem marked_actual_plumbing_consumer_check :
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
  MarkedPlumbingActualApplicationProofs.marked_actual_plumbing_consumer_check_aux

#print axioms marked_actual_plumbing_consumer_check

end MarkedFullBasePeriodOperators

#print axioms markedPlumbing_compactPeriodOperators_of_slitIdentification

set_option maxHeartbeats 400000 in
/-- The fixed compact family carries commuting flat period operators whose actions agree
with both printed numerators under one equivariant marking at each positive slit fibre.
Source: B. Severn, weil-qsqrt3 v1.5 §3.2, Definition 3.2 and Lemma 3.3,
and §8.1, Lemma 8.1 (TeX lines 185–204 and 467–473, checked against source).
The fixed unit-base statement is a Lean consumer contract. -/
public theorem markedPlumbing_actual_periodOperators :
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
  MarkedPlumbingActualApplicationProofs.markedPlumbing_actual_periodOperators_aux

#print axioms markedPlumbing_actual_periodOperators

end HodgeLean.Foundations.Program.G34Native
