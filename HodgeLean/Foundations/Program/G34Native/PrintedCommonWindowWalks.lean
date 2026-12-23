module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.PrintedCommonWindowWalksProofs
import HodgeLean.Foundations.Program.G34Native.CommonPrymVariationDefs
import HodgeLean.Foundations.Program.G34Native.MarkedFullBaseGlobalTopologyChecks

/-! Implication from the common-window atlas to deck-compatible subdivisions
for the actual printed compact family. -/

noncomputable section

open HodgeLean.Foundations.Program
open HodgeLean.Foundations.Library.Families
open HodgeLean.Foundations.Library.Families.CompactChartContinuation

namespace HodgeLean.Foundations.Program.G34Native

open MarkedCompactTotal (PrintedFibreMonodromyAgreement printedCommonWindowFamily)

open MarkedFullBaseGlobalSheet (centreCover)

/-- The printed compact family supplies the walks used by integral period continuation.
Source: `printed_common_window_atlas`, `printedCompactFibre_deck` and
`lebesgue_number_lemma_of_metric`; Hatcher, *Algebraic Topology*, §1.2 (subdivision of paths). -/
public theorem printedCommonWindow_hasWalks
    (hcover : IsCoveringMap MarkedFullBaseGlobalSheet.projection)
    (hmono : PrintedFibreMonodromyAgreement) :
    HasWalks (compactDeck (printedCommonWindowFamily hcover hmono)) :=
  printedCommonWindow_hasWalks_aux hcover hmono

local notation "D" => centreCover
local notation "B" => boundary_punctured 17

set_option maxHeartbeats 400000 in
example (hmono : PrintedFibreMonodromyAgreement) :
    let F := printedCommonWindowFamily MarkedFullBaseGlobalSheet.global_projection_isCoveringMap hmono
    let walks : HasWalks (compactDeck F) :=
      printedCommonWindow_hasWalks MarkedFullBaseGlobalSheet.global_projection_isCoveringMap hmono
    let move : ∀ {b c : B}, Path.Homotopic.Quotient b c → (D b).C ≃ₜ (D c).C :=
      fun p ↦ compactMove F walks p
    let P := fun b ↦ CommonPrymVariation.periodMark (D b)
    ∃ (hid : ∀ b (z : b6m_H1 (D b).C), b6m_H1Equiv (move (.refl b)) z = z)
      (hcomp : ∀ {b c d} (p : Path.Homotopic.Quotient b c) (q : Path.Homotopic.Quotient c d)
        (z : b6m_H1 (D b).C), b6m_H1Equiv (move (p.trans q)) z =
          b6m_H1Equiv (move q) (b6m_H1Equiv (move p) z)),
      let L := curvePeriodContinuation D P move hid hcomp
      ∀ {b c} (p : Path.Homotopic.Quotient b c) (g : PrintedReflectionGroup) (x : L.fiber b),
        L.transport p (curvePeriodLinearAction (D b) g x) =
          curvePeriodLinearAction (D c) g (L.transport p x) := by
  intro F walks move P
  obtain ⟨hid, hcomp, hdeck⟩ := compactMove_continuation_laws F walks
  exact ⟨hid, hcomp, curvePeriodContinuation_flat D P
    (fun b γ ↦ (b6m_period_comparison (D b).C).choose_spec γ) move hid hcomp hdeck⟩

end HodgeLean.Foundations.Program.G34Native

#print axioms HodgeLean.Foundations.Program.G34Native.printedCommonWindow_hasWalks
