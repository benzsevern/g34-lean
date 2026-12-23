module

public import HodgeLean.Foundations.Program.G34Native.MarkedRetainedSmoothingDefs
import HodgeLean.Foundations.Program.G34Native.MarkedRootTransportedDefs

public section

namespace HodgeLean.Foundations.Program.G34Native.MarkedRetainedSmoothingProofs

theorem retained_smoothing_at_degeneration_aux :
    (0 : Fin 17 → ℂ) ∈ retainedSmoothingW ∧
      retainedSmoothingSelector retainedSmoothingReference = printedCoverBase := by
  refine ⟨?_, marked_root_plumbing_selector_reference _
    (marked_root_plumbing_one_mem markedRootPlumbingExponent)⟩
  change (fun j ↦ (0 : ℂ) ^ markedRootPlumbingExponent j) ∈ marked_plumbing_neighborhood
  apply Set.mem_iInter.mpr
  intro j
  change ‖(0 : ℂ) ^ markedRootPlumbingExponent j‖ < (1001 / 1000 : ℝ)
  rw [zero_pow (Nat.ne_of_gt (marked_root_transported_exponent_pos j)), norm_zero]
  norm_num

#print axioms retained_smoothing_at_degeneration_aux

end HodgeLean.Foundations.Program.G34Native.MarkedRetainedSmoothingProofs
