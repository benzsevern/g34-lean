module

public import HodgeLean.Foundations.Library.Hilbert.CechPivotExact
public import HodgeLean.Foundations.Library.Hilbert.RegularitySteps

@[expose] public section

/-! # Solving the hyperplane coordinate relation at a nonzero pivot -/
noncomputable section
open ProjSpaceCech
namespace HodgeLean.Foundations.Library.Hilbert

/-- The defining equation acts as zero on its native quotient carrier. -/
theorem linearHyperplane_equation_zero {n : ℕ} (D : GradedModule ℂ n)
    (v : Fin (n + 1) → ℂ) :
    ∑ j, v j • (linearHyperplane D v).xMul j = 0 := by
  apply LinearMap.ext
  intro q
  induction q using Submodule.Quotient.induction_on with
  | _ a =>
    let Q := (LinearMap.range (linearEquationOperator D v)).mkQ
    have h₁ : (∑ j, v j • (linearHyperplane D v).xMul j) (Q a) =
        ∑ j, (v j • (linearHyperplane D v).xMul j) (Q a) :=
      LinearMap.sum_apply _ _ _
    have h₂ : (∑ j, (v j • (linearHyperplane D v).xMul j) (Q a)) =
        ∑ j, Q (v j • D.xMul j a) := by
      apply Finset.sum_congr rfl
      intro j _
      exact (map_smul Q (v j) (D.xMul j a)).symm
    have hsum := h₁.trans (h₂.trans (map_sum Q (fun j => v j • D.xMul j a) Finset.univ).symm)
    apply hsum.trans
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine ⟨a, ?_⟩
    simp only [linearEquationOperator, LinearMap.sum_apply, LinearMap.smul_apply]

/-- Checked: the selected nonzero coefficient makes its coordinate linearly
redundant on the actual hyperplane quotient.
Source: Hartshorne II.5, the coordinate cover of a linear hyperplane. -/
theorem linearHyperplane_pivot_relation {n : ℕ} (D : GradedModule ℂ (n + 1))
    (v : Fin (n + 1 + 1) → ℂ) (k : Fin (n + 1 + 1)) (hk : v k ≠ 0) :
    (linearHyperplane D v).xMul k =
      ∑ j : Fin (n + 1), (-(v k)⁻¹ * v (k.succAbove j)) •
        (linearHyperplane D v).xMul (k.succAbove j) := by
  have h := linearHyperplane_equation_zero D v
  rw [Fin.sum_univ_succAbove _ k] at h
  have he : v k • (linearHyperplane D v).xMul k =
      -(∑ j : Fin (n + 1), v (k.succAbove j) •
        (linearHyperplane D v).xMul (k.succAbove j)) := eq_neg_of_add_eq_zero_left h
  have h' := congrArg (fun x => (v k)⁻¹ • x) he
  rw [smul_smul, inv_mul_cancel₀ hk, one_smul, smul_neg, Finset.smul_sum,
    ← Finset.sum_neg_distrib] at h'
  simpa only [smul_smul, ← neg_smul, neg_mul] using h'

/-- Checked: the native hyperplane cover can omit any selected nonzero pivot
in every integer twist and cohomological degree.
Source: Hartshorne II.5 and III.4, affine Čech cover comparison. -/
def hyperplanePivotCohomologyEquiv {n : ℕ} (D : GradedModule ℂ (n + 1))
    (v : Fin (n + 1 + 1) → ℂ) (k : Fin (n + 1 + 1)) (hk : v k ≠ 0)
    (t : ℤ) (i : ℕ) :
    GradedModule.H ((linearHyperplane D v).shift t) i ≃ₗ[ℂ]
      GradedModule.H ((PivotDeletion.dropCoordinate k (linearHyperplane D v)).shift t) i :=
  PivotDeletion.cohomologyEquiv k ((linearHyperplane D v).shift t)
    (fun j => -(v k)⁻¹ * v (k.succAbove j))
    (linearHyperplane_pivot_relation D v k hk) i

#print axioms linearHyperplane_equation_zero
#print axioms linearHyperplane_pivot_relation
#print axioms hyperplanePivotCohomologyEquiv
end HodgeLean.Foundations.Library.Hilbert
