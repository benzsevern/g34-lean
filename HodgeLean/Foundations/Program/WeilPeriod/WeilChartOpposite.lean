module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilChartHermitian

@[expose] public section

noncomputable section
open scoped TensorProduct
namespace HodgeLean.Foundations.Program
variable {n : ℕ} [NeZero n] (d : Fin n ⊕ Fin n → ℤ) (r : Fin n ⊕ Fin n → ℝ)
    (hr : ∀ i, r i ≠ 0)
    (hnorm : ∀ i, (r i : ℂ) ^ 2 * d i =
      Sum.elim (fun _ => (1 : ℂ)) (fun _ => -1) i)
include hnorm in
/-- Pairing with a negative eigenvector reads the corresponding positive coordinate.
Source: van Geemen, LNM 1594, §§5.7–5.11. -/
theorem weil_chart_pairing_positive_coordinate (x : ℂ ⊗[ℤ] (weil_period_Lattice (Fin n ⊕ Fin n)))
    (hx : weil_period_omegaC x = (Complex.I * (Real.sqrt 3 : ℂ)) • x) (i : Fin n ⊕ Fin n) :
    Complex.I * (weil_period_E d).baseChange ℂ (weil_period_eigen r (-1) i) x =
      (2 / (Real.sqrt 3 : ℂ)) * (Sum.elim (fun _ => (1 : ℂ)) (fun _ => -1) i) *
        (weil_chart_eigenBasis r hr).repr x (1, i) := by
  classical
  have hrec : x = ∑ j : Fin n ⊕ Fin n,
      (weil_chart_eigenBasis r hr).repr x (1, j) • weil_period_eigen r 1 j := by
    simpa using weil_chart_eigen_reconstruction r hr 1 x (by simpa using hx)
  have hgram (j : Fin n ⊕ Fin n) :
      Complex.I * (weil_period_E d).baseChange ℂ (weil_period_eigen r (-1) i) (weil_period_eigen r 1 j) =
      if i = j then (2 / (Real.sqrt 3 : ℂ)) * (Sum.elim (fun _ => (1 : ℂ)) (fun _ => -1) i) else 0 := by
    simpa [weil_period_conj_eigen] using weil_chart_eigen_hermitian_gram d r hnorm (-1) (Or.inr rfl) i j
  conv_lhs => rw [hrec]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  simp_rw [mul_left_comm Complex.I, hgram, mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  cases i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> ring

#print axioms weil_chart_pairing_positive_coordinate

end HodgeLean.Foundations.Program
