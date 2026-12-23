module

public import HodgeLean.Foundations.Program.PeriodBoundary.BoundaryGraphChartNormalization
public import HodgeLean.Foundations.Library.Mathlib.FredholmAnalyticMatrix

@[expose] public section

/-!
# Holomorphy of normalized graph coordinates

The matrix inverse is taken only where the retained upper block is
invertible. These formulas do not assume an extension of the period map.
-/

noncomputable section
open Filter Topology

namespace HodgeLean.Foundations.Program

/-- The inverse upper block is entrywise holomorphic on its nonvanishing
minor locus, in any number of complex parameters.
Source: Griffiths--Harris, Principles of Algebraic Geometry, ch. 1, §5,
affine Grassmannian charts; the adjugate formula for matrix inversion. -/
theorem boundary_matrix_inverse_analytic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {r : ℕ}
    (A : E → Matrix (Fin r) (Fin r) ℂ) (U : Set E)
    (hA : ∀ i j, AnalyticOnNhd ℂ (fun u ↦ A u i j) U)
    (hdet : ∀ u ∈ U, (A u).det ≠ 0) (i j : Fin r) :
    AnalyticOnNhd ℂ (fun u ↦ (A u)⁻¹ i j) U := by
  have hadj : AnalyticOnNhd ℂ (fun u ↦ (A u).adjugate i j) U := by
    simp only [Matrix.adjugate_apply]
    apply HodgeLean.Foundations.b63r_mat_det_analytic
    intro k l
    by_cases hk : k = j
    · subst k
      simp only [Matrix.updateRow_self]
      exact analyticOnNhd_const
    · simp only [Matrix.updateRow_ne hk]
      exact hA k l
  have hformula : (fun u ↦ (A u)⁻¹ i j) =
      fun u ↦ ((A u).det)⁻¹ * (A u).adjugate i j := by
    funext u
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rfl
  rw [hformula]
  exact ((HodgeLean.Foundations.b63r_mat_det_analytic A hA).inv hdet).mul hadj

#print axioms boundary_matrix_inverse_analytic

/-- The normalized graph coordinates of an entrywise holomorphic
transverse block frame are jointly holomorphic.
Source: Griffiths--Harris, Principles of Algebraic Geometry, ch. 1, §5,
affine Grassmannian charts. -/
theorem boundary_graph_chart_analytic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {r s : ℕ}
    (A : E → Matrix (Fin r) (Fin r) ℂ) (B : E → Matrix (Fin s) (Fin r) ℂ)
    (U : Set E)
    (hA : ∀ i j, AnalyticOnNhd ℂ (fun u ↦ A u i j) U)
    (hB : ∀ k i, AnalyticOnNhd ℂ (fun u ↦ B u k i) U)
    (hdet : ∀ u ∈ U, (A u).det ≠ 0) (k : Fin s) (i : Fin r) :
    AnalyticOnNhd ℂ (fun u ↦ (B u * (A u)⁻¹) k i) U := by
  simp only [Matrix.mul_apply]
  apply Finset.analyticOnNhd_fun_sum
  intro j _
  exact (hB k j).mul (boundary_matrix_inverse_analytic A U hA hdet j i)

#print axioms boundary_graph_chart_analytic

end HodgeLean.Foundations.Program
