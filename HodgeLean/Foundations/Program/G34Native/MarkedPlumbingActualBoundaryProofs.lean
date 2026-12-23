module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedRootTransportedDefs
public import HodgeLean.Foundations.Program.G34Native.MarkedRootPlumbing
public import HodgeLean.Foundations.Program.G34Native.PrintedCommonWindowWalks
public import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalTopologyChecks
import HodgeLean.Foundations.Program.G34Native.MarkedPlumbingPeriodComparisonDefs

import HodgeLean.Foundations.Program.G34Native.CompactChartContinuationConsumer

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

theorem markedPlumbingActualBoundary_slitIdentification_aux :
    ∀ (b : boundary_punctured 17) (hb : ∀ k, 0 < (b.val k).re),
      let F := markedPlumbingTransportedFamily e he ⟨_, hmem b hb⟩
      ∃ A : (centreCover b).C ≃ₜ F.C,
        (∀ x, F.map (A x) = (centreCover b).map x) ∧
        (∀ (g : PrintedReflectionGroup) x, A (g • x) = g • A x) := by
  intro b hb F
  let t : marked_smoothing_domain (markedRootPlumbingChart e) :=
    ⟨fun j ↦ (markedRootPlumbingRadius : ℂ) * b.val j, hmem b hb⟩
  let D := markedPlumbingSelectedCover e he t
  have hD : centreCover b = D := by
    change markedPrintedGeometricPrymFamily.cover (MarkedFullBaseGlobalSheet.centreIndex b) =
      markedPrintedGeometricPrymFamily.cover (markedRootPlumbingSelector e t)
    exact congrArg markedPrintedGeometricPrymFamily.cover
      (MarkedFullBaseGlobalSheet.MarkedFullBaseGlobalSheetDefs.centreIndex_eq_slitSelector
        b hb t rfl)
  rw [hD]
  let lift := markedPlumbingPeriodLift e he t
  let E := lift.val
  refine ⟨E.symm, ?_, ?_⟩
  · intro x
    exact (lift.property.2.1 (E.symm x)).symm.trans
      (congrArg D.map (E.apply_symm_apply x))
  · intro g x
    apply E.symm_apply_eq.mpr
    exact (congrArg (fun y : D.C ↦ g • y) (E.apply_symm_apply x)).symm.trans
      (lift.property.2.2 g (E.symm x)).symm

theorem markedPlumbingActualBoundary_endpointLaws_aux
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
  compactMove_continuation_laws
    (printedCommonWindowFamily global_projection_isCoveringMap hmono)
    (printedCommonWindow_hasWalks global_projection_isCoveringMap hmono)

end HodgeLean.Foundations.Program.G34Native
