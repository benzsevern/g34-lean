module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedPhiChartInputsProofs

/-! Implication from the Appendix A branch chart and the marked reference
cover to a based selection on the positive slit. -/

@[expose] public section

noncomputable section
open Set
open scoped Matrix TensorProduct
open HodgeLean.Papers HodgeLean.RealDefs HodgeLean.Adapters
open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native

local notation "Plumbing" => smoothing_power_neighborhood marked_plumbing_neighborhood
local notation "Base" => (Fin 17 → ℂ)

set_option maxHeartbeats 400000 in
/-- The positive slit of the Appendix A plumbing chart selects the printed cover at
the all-ones parameter and keeps the ordered branches at every slit parameter.
Source: G34 v1.5, Lemma 8.2 and Appendix A; `markedRootPlumbingSelector`;
`markedPrintedCover_marking`. -/
theorem marked_plumbing_slit_indices
    (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) :
    (0 : Base) ∈ Plumbing e ∧
      ∃ h₁ : (1 : Base) ∈ marked_smoothing_domain (Plumbing e),
        ∃ s : marked_smoothing_domain (Plumbing e) → PrintedCoverIndex,
          s ⟨1, h₁⟩ = printedCoverBase ∧
          ∀ t, (markedPrintedGeometricPrymFamily.cover (s t)).root = printedMonodromy ∧
            (markedPrintedGeometricPrymFamily.cover (s t)).branch =
              marked_plumbing_branches (fun j ↦ t.val j ^ e j) :=
  marked_plumbing_slit_indices_aux e he

set_option maxHeartbeats 400000 in
example (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) :
    (1 : Base) ∈ marked_smoothing_domain (Plumbing e) := by
  obtain ⟨_, h₁, _⟩ := marked_plumbing_slit_indices e he
  exact h₁

end HodgeLean.Foundations.Program.G34Native
