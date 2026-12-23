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
/-- Riemann positivity in the negative eigenspace is the graph contraction inequality.
Source: van Geemen, LNM 1594, §§5.7–5.11. -/
theorem weil_chart_negative_positive
    (x : ℂ ⊗[ℤ] weil_period_Lattice (Fin n ⊕ Fin n))
    (hx : weil_period_omegaC x = (-Complex.I * (Real.sqrt 3 : ℂ)) • x)
    (hp : 0 < (Complex.I * (weil_period_E d).baseChange ℂ x
      (b2_conj (weil_period_Lattice (Fin n ⊕ Fin n)) x)).re) :
    ∑ i, Complex.normSq ((weil_chart_eigenBasis r hr).repr x (0, Sum.inr i)) <
      ∑ i, Complex.normSq ((weil_chart_eigenBasis r hr).repr x (0, Sum.inl i)) := by
  let u : Fin n ⊕ Fin n → ℂ := fun i => (weil_chart_eigenBasis r hr).repr x (0, i)
  have hrec : x = ∑ i, u i • weil_period_eigen r (-1) i := by
    simpa only [u, weil_chart_eigenBasis_apply, ite_true] using
      weil_chart_eigen_reconstruction r hr 0 x (by simpa using hx)
  have hsum : (∑ i, Sum.elim (fun _ => (1 : ℂ)) (fun _ => -1) i *
      (Complex.normSq (u i) : ℂ)) =
      ((∑ i : Fin n, Complex.normSq (u (Sum.inl i)) -
        ∑ i : Fin n, Complex.normSq (u (Sum.inr i)) : ℝ) : ℂ) := by
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, one_mul,
      neg_one_mul, Finset.sum_neg_distrib, Complex.ofReal_sub, Complex.ofReal_sum,
      sub_eq_add_neg, Complex.ofReal_add, Complex.ofReal_neg, map_sum]
  rw [hrec, weil_chart_eigen_sum_hermitian d r hnorm (-1) (Or.inr rfl), hsum] at hp
  have hfactor : 0 < (2 : ℝ) / Real.sqrt 3 := by positivity
  simp only [neg_neg, one_mul, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
    ← Complex.ofReal_mul, Complex.ofReal_re] at hp
  exact sub_pos.mp ((mul_pos_iff_of_pos_left hfactor).mp hp)

#print axioms weil_chart_negative_positive
end HodgeLean.Foundations.Program
