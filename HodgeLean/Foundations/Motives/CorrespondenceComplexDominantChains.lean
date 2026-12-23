module

public import HodgeLean.Foundations.Motives.CorrespondencePrincipalBoundary

@[expose] public section

/-! # Chains whose components dominate the complex parameter line
-/

noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Classical
open HodgeLean.Adapters HodgeLean.Foundations
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 400000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

/-- Keep the original coefficients precisely on the complex-dominant members. -/
def complexDominantChain
    (X : Over (Spec ↧ℂ)) [IsProper X.hom] (Z : AlgebraicCycle (a3n_T X).left ℚ) :
    AlgebraicCycle (a3n_T X).left ℚ :=
  ∑ y ∈ (a3m_support_finite Z).toFinset.filter
      (fun y => a3n_p X y = genericPoint (a3m_Pn 1)),
    a3m_smul (Z y) (Function.locallyFinsuppWithin.single y 1)

/-- Filtering the chain preserves each retained rational coefficient exactly. -/
theorem complexDominantChain_apply
    (X : Over (Spec ↧ℂ)) [IsProper X.hom] (Z : AlgebraicCycle (a3n_T X).left ℚ)
    (y : (a3n_T X).left) :
    complexDominantChain X Z y =
      if a3n_p X y = genericPoint (a3m_Pn 1) then Z y else 0 := by
  unfold complexDominantChain
  rw [a3m_sum_apply]
  simp only [a3m_smul_apply, Function.locallyFinsuppWithin.single_apply,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Function.mem_support]
  have haux (r : ℚ) (p : Prop) [Decidable p] :
      (if r ≠ 0 ∧ p then r else 0) = (if p then r else 0) := by
    by_cases hr : r = 0 <;> simp [hr]
  exact haux (Z y) (a3n_p X y = genericPoint (a3m_Pn 1))

/-- Principal-family boundaries preserve finite sums of rational chains. -/
theorem principal_boundary_sum
    (X : Over (Spec ↧ℂ)) [IsProper X.hom] {ι : Type*}
    (s : Finset ι) (F : ι → AlgebraicCycle (a3n_T X).left ℚ) :
    a3k_bd X (∑ i ∈ s, F i) = ∑ i ∈ s, a3k_bd X (F i) := by
  let B : AlgebraicCycle (a3n_T X).left ℚ →+ AlgebraicCycle X.left ℚ :=
    { toFun := a3k_bd X
      map_zero' := a3k_bd_zero X
      map_add' := a3k_bd_add X }
  exact map_sum B F s

/-- Removing the non-generic complex-parameter components preserves the boundary. -/
theorem complexDominantChain_boundary
    (X : Over (Spec ↧ℂ)) [IsProper X.hom] (Z : AlgebraicCycle (a3n_T X).left ℚ) :
    a3k_bd X (complexDominantChain X Z) = a3k_bd X Z := by
  unfold complexDominantChain
  rw [principal_boundary_sum, principal_boundary_eq_complex_generic_sum]
  apply Finset.sum_congr rfl
  intro y hy
  rw [a3k_bd_smul, a3k_bd_single]

/-- Every principal divisor is a boundary of a chain whose nonzero members
dominate the complex projective line. -/
theorem principal_mem_complex_dominant_boundary
    (X : Over (Spec ↧ℂ)) [IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (w : X.left) (φ : (cycleComponent X.left w).functionField) (hφ : φ ≠ 0) :
    ∃ Z : AlgebraicCycle (a3n_T X).left ℚ,
      (∀ y, Z y ≠ 0 → a3n_p X y = genericPoint (a3m_Pn 1)) ∧
      a3k_bd X Z = a2_principalCycle X.left ℚ w φ := by
  obtain ⟨Z, _, hZ⟩ := a3k_principal_mem_bd X w φ hφ
  refine ⟨complexDominantChain X Z, ?_, (complexDominantChain_boundary X Z).trans hZ⟩
  intro y hy
  by_contra hng
  exact hy (by rw [complexDominantChain_apply, ite_eq_right hng])

end HodgeLean.Foundations.Motives
