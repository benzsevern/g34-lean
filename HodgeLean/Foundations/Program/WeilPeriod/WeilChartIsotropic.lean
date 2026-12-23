module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilChartOpposite

@[expose] public section

noncomputable section
open scoped TensorProduct
namespace HodgeLean.Foundations.Program
variable {n : ℕ} [NeZero n] (d : Fin n ⊕ Fin n → ℤ) (r : Fin n ⊕ Fin n → ℝ)
    (hr : ∀ i, r i ≠ 0)
    (hnorm : ∀ i, (r i : ℂ) ^ 2 * d i =
      Sum.elim (fun _ => (1 : ℂ)) (fun _ => -1) i)
include hnorm in
/-- Orthogonality to a negative graph imposes the transposed graph equations.
Source: van Geemen, LNM 1594, §§5.7–5.11. -/
theorem weil_chart_opposite_graph_equations (A : Matrix (Fin n) (Fin n) ℂ)
    (x : ℂ ⊗[ℤ] (weil_period_Lattice (Fin n ⊕ Fin n)))
    (hx : weil_period_omegaC x = (Complex.I * (Real.sqrt 3 : ℂ)) • x)
    (hiso : ∀ i : Fin n, (weil_period_E d).baseChange ℂ
      (weil_period_eigen r (-1) (Sum.inl i) +
        ∑ j : Fin n, A j i • weil_period_eigen r (-1) (Sum.inr j)) x = 0) :
    ∀ i : Fin n, (weil_chart_eigenBasis r hr).repr x (1, Sum.inl i) =
      ∑ j : Fin n, A j i * (weil_chart_eigenBasis r hr).repr x (1, Sum.inr j) := by
  intro i
  have h := congrArg (fun z : ℂ => Complex.I * z) (hiso i)
  simp only [map_add, map_sum, map_smul, LinearMap.add_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, mul_add,
    Finset.mul_sum, mul_zero] at h
  simp_rw [mul_left_comm Complex.I, weil_chart_pairing_positive_coordinate d r hr hnorm x hx] at h
  simp only [Sum.elim_inl, Sum.elim_inr, mul_one, mul_neg_one] at h
  have hc : (2 / (Real.sqrt 3 : ℂ)) ≠ 0 := by
    apply div_ne_zero (by norm_num)
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp ?_).resolve_left hc
  rw [mul_sub, Finset.mul_sum]
  convert h using 1
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

#print axioms weil_chart_opposite_graph_equations

/-- The transposed equations reconstruct a positive eigenvector in the opposite graph frame.
Source: van Geemen, LNM 1594, §§5.7–5.11. -/
theorem weil_chart_positive_graph_reconstruction (A : Matrix (Fin n) (Fin n) ℂ)
    (x : ℂ ⊗[ℤ] (weil_period_Lattice (Fin n ⊕ Fin n)))
    (hx : weil_period_omegaC x = (Complex.I * (Real.sqrt 3 : ℂ)) • x)
    (heq : ∀ i : Fin n, (weil_chart_eigenBasis r hr).repr x (1, Sum.inl i) =
      ∑ j : Fin n, A j i * (weil_chart_eigenBasis r hr).repr x (1, Sum.inr j)) :
    x = ∑ j : Fin n, (weil_chart_eigenBasis r hr).repr x (1, Sum.inr j) •
      (weil_period_eigen r 1 (Sum.inr j) +
        ∑ i : Fin n, A j i • weil_period_eigen r 1 (Sum.inl i)) := by
  have hrec := weil_chart_eigen_reconstruction r hr 1 x (by simpa using hx)
  rw [Fintype.sum_sum_type] at hrec
  simp only [weil_chart_eigenBasis_apply, show (1 : Fin 2) ≠ 0 by decide, ite_false] at hrec
  conv_lhs => rw [hrec]
  simp_rw [heq]
  simp only [Finset.sum_smul, smul_add, Finset.smul_sum, smul_smul,
    Finset.sum_add_distrib]
  conv_lhs => rw [add_comm]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]

#print axioms weil_chart_positive_graph_reconstruction

end HodgeLean.Foundations.Program
