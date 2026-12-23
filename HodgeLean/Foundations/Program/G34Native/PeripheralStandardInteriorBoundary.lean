module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardInteriorAvoidance
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardBoundaryLines

@[expose] public section

/-! # Separating standard triangle interiors from all triangle boundaries -/

set_option maxHeartbeats 400000
noncomputable section
open Convexity
namespace HodgeLean.Foundations.Program.G34Native

/-- No standard triangle interior meets the boundary of any standard triangle. -/
theorem peripheral_standard_interior_boundary_ne (n : ℕ) (τ σ : hg2_Tri Unit (n + 2))
    (a c : StdSimplex ℝ (Fin 3)) (ha : ∀ j, 0 < a.weights j)
    (hc : ∃ j, c.weights j = 0) :
    peripheralStandardTriangle n τ a ≠ peripheralStandardTriangle n σ c := by
  intro heq
  obtain ⟨w, hw, hav, hprof⟩ := peripheral_standard_interior_avoids_profiles n τ a ha
  rcases peripheral_standard_boundary_lines n σ c hc with hinf | ⟨z, hz, hlines⟩
  · exact OnePoint.coe_ne_infty _ (hw.symm.trans (heq.trans hinf))
  · have hwz := OnePoint.coe_injective (hw.symm.trans (heq.trans hz))
    subst z
    rcases hlines with ⟨haxis, hy⟩ | ⟨hy, ⟨j, hj⟩ | ⟨j, hj⟩⟩
    · rcases hav with h | h
      · exact h haxis
      · exact (not_lt_of_ge hy) h
    · exact (hprof hy).1 j hj
    · exact (hprof hy).2 j hj

#print axioms peripheral_standard_interior_boundary_ne
end HodgeLean.Foundations.Program.G34Native
