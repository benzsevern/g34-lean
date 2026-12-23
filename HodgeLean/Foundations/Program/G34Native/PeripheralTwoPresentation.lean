module

public import HodgeLean.Foundations.Program.G34Native.PeripheralPresentationGeneration
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! # The two-puncture presentation is cyclic -/

set_option maxHeartbeats 400000
noncomputable section

namespace HodgeLean.Foundations.Program.G34Native

/-- In a two-generator peripheral presentation, either generator generates the group. -/
theorem peripheral_two_presentation_cyclic {A : Type} [Group A]
    (a : Fin 2 → A) (ha : (List.ofFn a).reverse.prod = 1)
    (hu : ∀ (H : Type) [Group H] (v : Fin 2 → H),
      (List.ofFn v).reverse.prod = 1 →
      ∃! φ : A →* H, ∀ j, φ (a j) = v j) : IsCyclic A := by
  have hp : a 1 * a 0 = 1 := by simpa [List.ofFn_succ] using ha
  have h1 : a 1 = (a 0)⁻¹ := eq_inv_of_mul_eq_one_left hp
  have hS : Subgroup.closure (Set.range a) ≤ Subgroup.zpowers (a 0) := by
    apply (Subgroup.closure_le _).2
    rintro x ⟨i, rfl⟩
    fin_cases i
    · exact Subgroup.mem_zpowers _
    · change a 1 ∈ Subgroup.zpowers (a 0)
      rw [h1]
      exact (Subgroup.zpowers (a 0)).inv_mem (Subgroup.mem_zpowers _)
  rw [peripheral_presentation_generates a ha hu] at hS
  exact isCyclic_iff_exists_zpowers_eq_top.mpr ⟨a 0, top_unique hS⟩

#print axioms peripheral_two_presentation_cyclic

end HodgeLean.Foundations.Program.G34Native
