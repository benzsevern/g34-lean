module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodGraph

@[expose] public section

noncomputable section
open scoped TensorProduct
namespace HodgeLean.Foundations.Program
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable (r : ι → ℝ) (hr : ∀ i, r i ≠ 0)

include hr in
set_option maxHeartbeats 400000 in
/-- The two normalized eigenspace frames together give independent coordinates.
Source: van Geemen, LNM 1594, §§5.7–5.11. -/
theorem weil_chart_eigen_independent :
    LinearIndependent ℂ (fun p : Fin 2 × ι =>
      weil_period_eigen r (if p.1 = 0 then -1 else 1) p.2) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg p
  rw [Fintype.sum_prod_type, Fin.sum_univ_two] at hg
  rcases p with ⟨a, i⟩
  have hs : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  have h0 := congrArg (weil_period_spectral (-1) i) hg
  have h1 := congrArg (weil_period_spectral 1 i) hg
  simp only [map_add, map_sum, map_smul, map_zero,
    weil_period_spectral_eigen, ite_true, smul_eq_mul] at h0 h1
  norm_num at h0 h1
  have hn : (r i : ℂ) ≠ 0 := by exact_mod_cast hr i
  fin_cases a
  · exact h0.resolve_right (hr i)
  · exact h1.resolve_right (hr i)

#print axioms weil_chart_eigen_independent

/-- The normalized eigenvectors as a basis of the fixed lattice complexification.
Source: van Geemen, LNM 1594, §§5.7–5.11. -/
def weil_chart_eigenBasis : Module.Basis (Fin 2 × ι) ℂ (ℂ ⊗[ℤ] weil_period_Lattice ι) :=
  basisOfLinearIndependentOfCardEqFinrank (weil_chart_eigen_independent r hr)
    (by rw [Module.finrank_eq_card_basis weil_period_basis]; simp [Fintype.card_prod, Nat.mul_comm])

@[simp]
theorem weil_chart_eigenBasis_apply (p : Fin 2 × ι) :
    weil_chart_eigenBasis r hr p = weil_period_eigen r (if p.1 = 0 then -1 else 1) p.2 := by
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) p

#print axioms weil_chart_eigenBasis_apply

/-- The fixed quadratic action is diagonal in the normalized period basis.
Source: van Geemen, LNM 1594, §§5.7–5.11. -/
theorem weil_chart_omega_eigenBasis (p : Fin 2 × ι) :
    weil_period_omegaC (weil_chart_eigenBasis r hr p) =
      ((if p.1 = 0 then -1 else 1) * Complex.I * (Real.sqrt 3 : ℂ)) •
        weil_chart_eigenBasis r hr p := by
  rw [weil_chart_eigenBasis_apply r hr]
  apply weil_period_omegaC_eigen
  split_ifs <;> simp

#print axioms weil_chart_omega_eigenBasis

/-- Coordinatewise diagonal action on arbitrary complexified lattice vectors.
Source: van Geemen, LNM 1594, §§5.7–5.11. -/
theorem weil_chart_repr_omega (x : ℂ ⊗[ℤ] weil_period_Lattice ι) (p : Fin 2 × ι) :
    (weil_chart_eigenBasis r hr).repr (weil_period_omegaC x) p =
      ((if p.1 = 0 then -1 else 1) * Complex.I * (Real.sqrt 3 : ℂ)) *
        (weil_chart_eigenBasis r hr).repr x p := by
  classical
  conv_lhs => rw [← (weil_chart_eigenBasis r hr).sum_repr x]
  simp only [map_sum, map_smul, weil_chart_omega_eigenBasis, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

#print axioms weil_chart_repr_omega

/-- An eigenvector has no coordinates in the opposite eigenspace.
Source: van Geemen, LNM 1594, §§5.7–5.11. -/
theorem weil_chart_eigen_support (a b : Fin 2) (hab : a ≠ b)
    (x : ℂ ⊗[ℤ] weil_period_Lattice ι)
    (hx : weil_period_omegaC x =
      ((if a = 0 then -1 else 1) * Complex.I * (Real.sqrt 3 : ℂ)) • x)
    (i : ι) : (weil_chart_eigenBasis r hr).repr x (b, i) = 0 := by
  have h := congrArg (fun v => (weil_chart_eigenBasis r hr).repr v (b, i)) hx
  rw [weil_chart_repr_omega r hr, map_smul, Finsupp.smul_apply, smul_eq_mul] at h
  have hs : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  have hd : ((if b = 0 then -1 else 1) * Complex.I * (Real.sqrt 3 : ℂ)) -
      ((if a = 0 then -1 else 1) * Complex.I * (Real.sqrt 3 : ℂ)) ≠ 0 := by
    have hsign : (if b = 0 then (-1 : ℂ) else 1) -
        (if a = 0 then -1 else 1) ≠ 0 := by
      fin_cases a <;> fin_cases b <;> simp_all <;> norm_num
    convert mul_ne_zero (mul_ne_zero hsign Complex.I_ne_zero) hs using 1 <;> ring
  exact (mul_eq_zero.mp (by rw [sub_mul, h, sub_self])).resolve_left hd

#print axioms weil_chart_eigen_support

end HodgeLean.Foundations.Program
