module
-- shake: keep-all

public import HodgeLean.Foundations.Program.G34Native.MarkedRootPlumbingDefs

@[expose] public section

noncomputable section

open scoped UpperHalfPlane
open HodgeLean.Foundations.Program

namespace HodgeLean.Foundations.Program.G34Native

theorem marked_root_plumbing_selector_reference_aux
    (e : Fin 17 → ℕ) (h₁ : (1 : Fin 17 → ℂ) ∈ marked_smoothing_domain
      (markedRootPlumbingChart e)) :
    markedRootPlumbingSelector e ⟨1, h₁⟩ = printedCoverBase := by
  let indexOfBranch (b : {p : Fin 20 → OnePoint ℂ // Function.Injective p}) :
      PrintedCoverIndex := ⟨printedMonodromy, Relation.EqvGen.refl _, b.val, b.property, none⟩
  have hconfig :
      (⟨markedPlumbingBaseBranches e ⟨1, h₁⟩, markedPlumbingBaseBranches_injective e ⟨1, h₁⟩⟩ :
        {p : Fin 20 → OnePoint ℂ // Function.Injective p}) =
      ⟨printedCoverBase.branch, printedCoverBase.distinct⟩ :=
    Subtype.ext (marked_plumbing_base_branches_reference e)
  have hreference :
      (⟨1, h₁⟩ : marked_smoothing_domain (markedRootPlumbingChart e)).val = 1 := rfl
  rw [markedRootPlumbingSelector, if_pos hreference]
  exact congrArg indexOfBranch hconfig


theorem marked_root_plumbing_radius_mem_aux
    (e : Fin 17 → ℕ) (b : boundary_punctured 17)
    (hb : ∀ j, 0 < (b.val j).re) :
    (fun j ↦ (markedRootPlumbingRadius : ℂ) * b.val j) ∈
      marked_smoothing_domain (markedRootPlumbingChart e) := by
  constructor
  · change (fun j ↦ ((markedRootPlumbingRadius : ℂ) * b.val j) ^ e j) ∈
      marked_plumbing_neighborhood
    apply Set.mem_iInter.mpr
    intro j
    change ‖(((1 : ℝ) : ℂ) * b.val j) ^ e j‖ < (1001 / 1000 : ℝ)
    have hj : 0 < ‖b.val j‖ ∧ ‖b.val j‖ < 1 := b.property j
    rw [Complex.ofReal_one, one_mul, norm_pow]
    exact (pow_le_one₀ (norm_nonneg _) hj.2.le).trans_lt (by norm_num)
  · intro j
    change 0 < (((1 : ℝ) : ℂ) * b.val j).re
    simpa only [Complex.ofReal_one, one_mul] using hb j

theorem marked_root_plumbing_reference_pos_aux
    : ∀ j, 0 < ((boundary_cover 17 (fun _ ↦ markedRootPlumbingReference)).val j).re := by
  intro j
  change 0 < (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * Complex.I / (1 : ℝ))).re
  have hexponent :
      2 * (Real.pi : ℂ) * Complex.I * Complex.I / (1 : ℝ) =
        ((-(2 * Real.pi) : ℝ) : ℂ) := by
    rw [Complex.ofReal_one, div_one, mul_assoc (2 * (Real.pi : ℂ)), Complex.I_mul_I]
    push_cast
    ring
  rw [hexponent, Complex.exp_ofReal_re]
  exact Real.exp_pos _

#print axioms marked_root_plumbing_selector_reference_aux
#print axioms marked_root_plumbing_radius_mem_aux
#print axioms marked_root_plumbing_reference_pos_aux

end HodgeLean.Foundations.Program.G34Native
