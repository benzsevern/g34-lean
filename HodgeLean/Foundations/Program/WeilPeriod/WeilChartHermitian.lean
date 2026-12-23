module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilChartReconstruction

@[expose] public section

noncomputable section
open scoped TensorProduct
namespace HodgeLean.Foundations.Program
variable {n : ℕ} [NeZero n] (d : Fin n ⊕ Fin n → ℤ) (r : Fin n ⊕ Fin n → ℝ)
variable (hnorm : ∀ i, (r i : ℂ) ^ 2 * d i =
  Sum.elim (fun _ => (1 : ℂ)) (fun _ => -1) i)

include hnorm in
/-- The Riemann Hermitian pairing is diagonal on each normalized eigenspace.
Source: van Geemen, LNM 1594, §§5.7–5.11. -/
theorem weil_chart_eigen_hermitian_gram (s : ℂ) (hs : s = 1 ∨ s = -1)
    (i j : Fin n ⊕ Fin n) :
    Complex.I * (weil_period_E d).baseChange ℂ (weil_period_eigen r s i)
      (b2_conj (weil_period_Lattice (Fin n ⊕ Fin n)) (weil_period_eigen r s j)) =
      if i = j then (-s) * (2 / (Real.sqrt 3 : ℂ)) *
        (Sum.elim (fun _ => (1 : ℂ)) (fun _ => -1) i) else 0 := by
  rw [weil_period_conj_eigen r s hs, weil_period_pairing_eigen]
  by_cases hij : i = j
  · subst j
    simp only [ite_true, hnorm]
    have hr : (Real.sqrt 3 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
    field_simp [hr, Complex.I_ne_zero]
    ring
  · simp [hij]

#print axioms weil_chart_eigen_hermitian_gram

include hnorm in
/-- The Riemann value of an eigenspace vector is its signed sum of squared coordinates.
Source: van Geemen, LNM 1594, §§5.7–5.11. -/
theorem weil_chart_eigen_sum_hermitian (s : ℂ) (hs : s = 1 ∨ s = -1)
    (u : Fin n ⊕ Fin n → ℂ) :
    Complex.I * (weil_period_E d).baseChange ℂ (∑ i, u i • weil_period_eigen r s i)
      (b2_conj (weil_period_Lattice (Fin n ⊕ Fin n)) (∑ i, u i • weil_period_eigen r s i)) =
      (-s) * (2 / (Real.sqrt 3 : ℂ)) *
        ∑ i, (Sum.elim (fun _ => (1 : ℂ)) (fun _ => -1) i) * (Complex.normSq (u i) : ℂ) := by
  have hexpand :
      Complex.I * (weil_period_E d).baseChange ℂ (∑ i, u i • weil_period_eigen r s i)
        (b2_conj (weil_period_Lattice (Fin n ⊕ Fin n)) (∑ i, u i • weil_period_eigen r s i)) =
      ∑ i, ∑ j, u i * (starRingEnd ℂ) (u j) *
        (Complex.I * (weil_period_E d).baseChange ℂ (weil_period_eigen r s i)
          (b2_conj (weil_period_Lattice (Fin n ⊕ Fin n)) (weil_period_eigen r s j))) := by
    simp only [map_sum, map_smul, b2a_conj_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hexpand]
  simp_rw [weil_chart_eigen_hermitian_gram d r hnorm s hs]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.normSq_eq_conj_mul_self]
  cases i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> ring

#print axioms weil_chart_eigen_sum_hermitian

end HodgeLean.Foundations.Program
