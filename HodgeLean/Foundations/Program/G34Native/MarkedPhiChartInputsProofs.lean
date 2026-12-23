module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedRootPlumbing
public import HodgeLean.Foundations.Program.G34Native.MarkedPeriodMarkings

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
theorem marked_plumbing_slit_indices_aux
    (e : Fin 17 → ℕ) (he : ∀ j, 0 < e j) :
    (0 : Base) ∈ Plumbing e ∧
      ∃ h₁ : (1 : Base) ∈ marked_smoothing_domain (Plumbing e),
        ∃ s : marked_smoothing_domain (Plumbing e) → PrintedCoverIndex,
          s ⟨1, h₁⟩ = printedCoverBase ∧
          ∀ t, (markedPrintedGeometricPrymFamily.cover (s t)).root = printedMonodromy ∧
            (markedPrintedGeometricPrymFamily.cover (s t)).branch =
              marked_plumbing_branches (fun j ↦ t.val j ^ e j) := by
  have hzero : (0 : Base) ∈ marked_plumbing_neighborhood := by
    apply Set.mem_iInter.mpr
    intro j
    change ‖(0 : ℂ)‖ < (1001 / 1000 : ℝ)
    norm_num
  have hW0 : (0 : Base) ∈ Plumbing e := by
    change (fun j ↦ (0 : Base) j ^ e j) ∈ marked_plumbing_neighborhood
    have hpower : (fun j ↦ (0 : Base) j ^ e j) = 0 :=
      funext fun j ↦ zero_pow (Nat.ne_of_gt (he j))
    rw [hpower]
    exact hzero
  refine ⟨hW0, marked_root_plumbing_one_mem e, markedRootPlumbingSelector e,
    marked_root_plumbing_selector_reference e _, ?_⟩
  intro t
  exact markedPrintedCover_marking (markedRootPlumbingSelector e t)

#print axioms marked_plumbing_slit_indices_aux

end HodgeLean.Foundations.Program.G34Native
