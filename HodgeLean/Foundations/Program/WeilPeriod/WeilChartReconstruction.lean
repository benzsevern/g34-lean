module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilChartEigen

@[expose] public section

noncomputable section
open scoped TensorProduct
namespace HodgeLean.Foundations.Program
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable (r : ι → ℝ) (hr : ∀ i, r i ≠ 0)

/-- Reconstruct an eigenvector from the coordinates in its eigenspace.
Source: van Geemen, LNM 1594, §§5.7–5.11. -/
theorem weil_chart_eigen_reconstruction (a : Fin 2) (x : ℂ ⊗[ℤ] weil_period_Lattice ι)
    (hx : weil_period_omegaC x =
      ((if a = 0 then -1 else 1) * Complex.I * (Real.sqrt 3 : ℂ)) • x) :
    x = ∑ i : ι, (weil_chart_eigenBasis r hr).repr x (a, i) • (weil_chart_eigenBasis r hr) (a, i) := by
  classical
  conv_lhs => rw [← (weil_chart_eigenBasis r hr).sum_repr x]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_single a
  · intro b _ hba
    apply Finset.sum_eq_zero
    intro i _
    rw [weil_chart_eigen_support r hr a b hba.symm x hx i, zero_smul]
  · simp

#print axioms weil_chart_eigen_reconstruction

end HodgeLean.Foundations.Program
