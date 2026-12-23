module

public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardInteriorCoordinates
public import HodgeLean.Foundations.Program.G34Native.PeripheralStandardProfileSeparation

@[expose] public section

/-! # Disjointness of standard triangle interiors at arbitrary rank -/

set_option maxHeartbeats 400000
noncomputable section
open Convexity
namespace HodgeLean.Foundations.Program.G34Native

/-- An interior point belongs to only one indexed standard triangle. -/
theorem peripheral_standard_interior_unique (n : ℕ) (τ σ : hg2_Tri Unit (n + 2))
    (a c : StdSimplex ℝ (Fin 3)) (ha : ∀ j, 0 < a.weights j)
    (hc : ∀ j, 0 < c.weights j)
    (heq : peripheralStandardTriangle n τ a = peripheralStandardTriangle n σ c) : τ = σ := by
  obtain ⟨w, hw, h⟩ := peripheral_standard_interior_coordinates n τ a ha
  obtain ⟨z, hz, h'⟩ := peripheral_standard_interior_coordinates n σ c hc
  have hwz := OnePoint.coe_injective (hw.symm.trans (heq.trans hz))
  subst z
  rcases τ with ⟨i, ⟨⟩⟩ | ⟨i, ⟨⟩⟩ <;> rcases σ with ⟨j, ⟨⟩⟩ | ⟨j, ⟨⟩⟩ <;>
    dsimp only at h h' <;> split_ifs at h h' with hi hj
  all_goals first
    | (have hij := peripheral_standard_profile_AA n i j hi hj _
         h.2.2.1 h.2.2.2 h'.2.2.1 h'.2.2.2
       subst j; rfl)
    | (have hij := peripheral_standard_profile_BB n i j hi hj _
         h.2.2.1 h.2.2.2 h'.2.2.1 h'.2.2.2
       subst j; rfl)
    | (exact (peripheral_standard_profile_AB n i j hi hj _
         h.2.2.1 h.2.2.2 h'.2.2.1 h'.2.2.2).elim)
    | (exact (peripheral_standard_profile_AB n j i hj hi _
         h'.2.2.1 h'.2.2.2 h.2.2.1 h.2.2.2).elim)
    | (exact (lt_trans h.1 h'.1).false.elim)
    | (exact (lt_trans h'.1 h.1).false.elim)
    | (exfalso; linarith [h.2, h'.2])
    | (have hij : i = j := Fin.ext (by omega)
       subst j; rfl)

#print axioms peripheral_standard_interior_unique
end HodgeLean.Foundations.Program.G34Native
