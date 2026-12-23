module

public import HodgeLean.Foundations.Program.G34Native.PrintedReflectionGroup
public import HodgeLean.Foundations.Program.HurwitzPrym

@[expose] public section

/-! # The printed based monodromy in the faithful group -/
noncomputable section
open HodgeLean.Papers
namespace HodgeLean.Foundations.Program.G34Native

/-- The twenty specified based branch generators.
Source: G34 v1.5, Section 9 and Appendix A. -/
def printedMonodromy (j : Fin 20) : PrintedReflectionGroup :=
  printedGenerator ⟨j.val / 2, by omega⟩

/-- The group tuple has exactly the matrix marking. Source: G34 v1.5, Section 9 and Appendix A. -/
theorem printedMonodromy_matrix :
    (fun j ↦ printedMatrix (printedMonodromy j)) = g34h_tuple skelg34_omega := rfl

/-- A matrix Nielsen tuple lifts to a group Nielsen tuple through the faithful realization.
Source: Völklein, Groups as Galois Groups, Ch. 2; injectivity and the generated image. -/
theorem printedMatrix_nielsen {g : Fin 20 → PrintedReflectionGroup}
    (hg : g34h_Nielsen (fun j ↦ printedMatrix (g j))) : b4_Nielsen g := by
  constructor
  · apply printedMatrix_injective
    rw [map_one, map_list_prod, List.map_ofFn]
    exact hg.2.1
  · apply top_unique
    intro a _
    have hM : printedMatrix a ∈ g34h_G := by
      change printedMatrix a ∈ (g34h_G : Set _)
      rw [← printedMatrix_range]
      exact ⟨a, rfl⟩
    rw [← hg.2.2] at hM
    have lift : ∀ M ∈ Submonoid.closure (Set.range (fun j ↦ printedMatrix (g j))),
        ∃ b ∈ Subgroup.closure (Set.range g), printedMatrix b = M := by
      intro M hM
      induction hM using Submonoid.closure_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        exact ⟨g j, Subgroup.subset_closure ⟨j, rfl⟩, rfl⟩
      | one => exact ⟨1, Subgroup.one_mem _, map_one _⟩
      | mul x y hx hy ihx ihy =>
        obtain ⟨b, hb, rfl⟩ := ihx
        obtain ⟨c, hc, rfl⟩ := ihy
        exact ⟨b * c, Subgroup.mul_mem _ hb hc, map_mul _ _ _⟩
    obtain ⟨b, hb, hab⟩ := lift _ hM
    rwa [printedMatrix_injective hab] at hb

/-- The specified tuple is Nielsen in the actual group.
Source: G34 v1.5, Section 9; `g34h_tuple_nielsen`. -/
theorem printedMonodromy_nielsen : b4_Nielsen printedMonodromy :=
  printedMatrix_nielsen g34h_tuple_nielsen

/-- Every specified branch generator is nontrivial.
Source: G34 v1.5, Section 9, order-two reflections. -/
theorem printedMonodromy_nontrivial (j : Fin 20) : printedMonodromy j ≠ 1 := by
  intro h
  have hM := congrArg printedMatrix h
  have hr := g34h_rank_refl_sub_one _ g34h_omega_sq_add
    (⟨j.val / 2, by omega⟩ : Fin 10)
  change g34h_refl skelg34_omega _ = printedMatrix 1 at hM
  rw [map_one] at hM
  rw [hM, sub_self, Matrix.rank_zero] at hr
  exact zero_ne_one hr

#print axioms printedMatrix_nielsen
#print axioms printedMonodromy_nielsen
#print axioms printedMonodromy_nontrivial
end HodgeLean.Foundations.Program.G34Native
