module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingActualBoundaryProofs

/-! Implications from the shared positive slit chart and the actual compact
fibre to the slit input of the retained period operator construction. -/

@[expose] public section

noncomputable section

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)
open MarkedFullBaseGlobalSheet (centreCover global_projection_isCoveringMap)

local notation "e" => markedRootPlumbingExponent
local notation "he" => marked_root_transported_exponent_pos
local notation "hmem" => marked_root_plumbing_radius_mem markedRootPlumbingExponent

/-- Over the positive boundary slit, compare the actual compact fibre with the
transported slit fibre over the same sphere and with the same deck labels.
Source: `MarkedFullBaseGlobalSheetDefs.centreIndex_eq_slitSelector`,
`markedPlumbingPeriodLift` (projection and labelled action). -/
theorem markedPlumbingActualBoundary_slitIdentification :
    ∀ (b : boundary_punctured 17) (hb : ∀ k, 0 < (b.val k).re),
      let F := markedPlumbingTransportedFamily e he ⟨_, hmem b hb⟩
      ∃ A : (centreCover b).C ≃ₜ F.C,
        (∀ x, F.map (A x) = (centreCover b).map x) ∧
        (∀ (g : PrintedReflectionGroup) x, A (g • x) = g • A x) :=
  markedPlumbingActualBoundary_slitIdentification_aux

example (b : boundary_punctured 17) (hb : ∀ k, 0 < (b.val k).re) :=
  markedPlumbingActualBoundary_slitIdentification b hb

/-- The common-window endpoint transport satisfies the two homology laws and
preserves the named deck action on the actual compact fibres.
Source: `printedCommonWindow_hasWalks` and `compactMove_continuation_laws`. -/
theorem markedPlumbingActualBoundary_endpointLaws
    (hmono : PrintedFibreMonodromyAgreement) :
    let F := printedCommonWindowFamily global_projection_isCoveringMap hmono
    let walks : HasWalks (compactDeck F) :=
      printedCommonWindow_hasWalks global_projection_isCoveringMap hmono
    let move : ∀ {b c : boundary_punctured 17},
        Path.Homotopic.Quotient b c → (centreCover b).C ≃ₜ (centreCover c).C :=
      fun p ↦ compactMove F walks p
    (∀ b (z : b6m_H1 (centreCover b).C),
      b6m_H1Equiv (move (Path.Homotopic.Quotient.refl b)) z = z) ∧
    (∀ {b c d} (p : Path.Homotopic.Quotient b c) (q : Path.Homotopic.Quotient c d)
      (z : b6m_H1 (centreCover b).C),
      b6m_H1Equiv (move (p.trans q)) z = b6m_H1Equiv (move q) (b6m_H1Equiv (move p) z)) ∧
    (∀ {b c} (p : Path.Homotopic.Quotient b c) (g : PrintedReflectionGroup)
      (x : (centreCover b).C),
      move p (g • x) = g • move p x) :=
  markedPlumbingActualBoundary_endpointLaws_aux hmono

example (hmono : PrintedFibreMonodromyAgreement) :=
  markedPlumbingActualBoundary_endpointLaws hmono

end HodgeLean.Foundations.Program.G34Native
