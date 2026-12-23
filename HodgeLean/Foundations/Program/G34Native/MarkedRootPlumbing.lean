module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedRootPlumbingProofs

/-! Implication from the powered plumbing chart to the printed cover index at one and
the chart conditions for the rescaled boundary slit. -/

@[expose] public section

noncomputable section

open scoped UpperHalfPlane
open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native

/-- The all-ones slit point selects the printed reference cover index.
Source: `marked_plumbing_base_branches_reference` and `printedCoverBase`. -/
theorem marked_root_plumbing_selector_reference
    (e : Fin 17 → ℕ) (h₁ : (1 : Fin 17 → ℂ) ∈ marked_smoothing_domain
      (markedRootPlumbingChart e)) :
    markedRootPlumbingSelector e ⟨1, h₁⟩ = printedCoverBase :=
  marked_root_plumbing_selector_reference_aux e h₁

example (e : Fin 17 → ℕ) (h₁ : (1 : Fin 17 → ℂ) ∈ marked_smoothing_domain
    (markedRootPlumbingChart e)) :
    (markedRootPlumbingSelector e ⟨1, h₁⟩).branch = printedCoverBase.branch :=
  congrArg (fun (i : PrintedCoverIndex) ↦ i.branch)
    (marked_root_plumbing_selector_reference e h₁)

/-- The rescaled positive slit lies inside the powered plumbing chart.
Source: `boundary_punctured` and the polydisc bound in `marked_plumbing_neighborhood`. -/
theorem marked_root_plumbing_radius_mem
    (e : Fin 17 → ℕ) (b : boundary_punctured 17)
    (hb : ∀ j, 0 < (b.val j).re) :
    (fun j ↦ (markedRootPlumbingRadius : ℂ) * b.val j) ∈
      marked_smoothing_domain (markedRootPlumbingChart e) :=
  marked_root_plumbing_radius_mem_aux e b hb

example
    (e : Fin 17 → ℕ) (b : boundary_punctured 17)
    (hb : ∀ j, 0 < (b.val j).re) :
    (fun j ↦ (markedRootPlumbingRadius : ℂ) * b.val j) ∈
      marked_smoothing_domain (markedRootPlumbingChart e) :=
  marked_root_plumbing_radius_mem e b hb

/-- The rescaled positive reference lies on the positive logarithm branch.
Source: `boundary_cover` and positivity of the real exponential. -/
theorem marked_root_plumbing_reference_pos
    : ∀ j, 0 < ((boundary_cover 17 (fun _ ↦ markedRootPlumbingReference)).val j).re :=
  marked_root_plumbing_reference_pos_aux

example
    : ∀ j, 0 < ((boundary_cover 17 (fun _ ↦ markedRootPlumbingReference)).val j).re :=
  marked_root_plumbing_reference_pos

end HodgeLean.Foundations.Program.G34Native
