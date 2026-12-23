module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilPeriodLattice

@[expose] public section

/-! Quadratic eigenvectors and the trace form in arbitrary finite rank. -/
noncomputable section
open scoped TensorProduct ComplexOrder
namespace HodgeLean.Foundations.Program
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Complexification of multiplication by the quadratic generator.
Source: van Geemen, LNM 1594, §§5.7–5.10. -/
def weil_period_omegaC := (weil_period_omega (ι := ι)).baseChange ℂ
example (c : ℂ) (x : weil_period_Lattice ι) :
    weil_period_omegaC (c ⊗ₜ[ℤ] x) = c ⊗ₜ[ℤ] weil_period_omega x := rfl

/-- Eigenvectors with a specified real normalization in each quadratic coordinate.
Source: van Geemen, LNM 1594, §§5.7–5.10. -/
def weil_period_eigen (r : ι → ℝ) (s : ℂ) (i : ι) : ℂ ⊗[ℤ] weil_period_Lattice ι :=
  (r i : ℂ) • (weil_period_basis (i, 0) +
    (s / (Complex.I * (Real.sqrt 3 : ℂ))) • weil_period_basis (i, 1))
example (r : ι → ℝ) (s : ℂ) (i : ι) :
    weil_period_eigen r s i = (r i : ℂ) • (weil_period_basis (i, 0) +
      (s / (Complex.I * (Real.sqrt 3 : ℂ))) • weil_period_basis (i, 1)) := rfl

/-- Coordinate identity for the complexified integral trace lattice.
Source: van Geemen, LNM 1594, §§5.7–5.10. -/
theorem weil_period_omegaC_basis_zero (i : ι) :
    weil_period_omegaC (weil_period_basis (i, 0)) = weil_period_basis (i, 1) := by
  simp only [weil_period_basis, Module.Basis.baseChange_apply]
  change (1 : ℂ) ⊗ₜ[ℤ] weil_period_omega (Pi.basisFun ℤ (ι × Fin 2) (i, 0)) = _
  rw [show weil_period_omega (Pi.basisFun ℤ (ι × Fin 2) (i, 0)) =
      Pi.basisFun ℤ (ι × Fin 2) (i, 1) by
    ext p
    rcases p with ⟨j, k⟩
    fin_cases k <;> simp [weil_period_omega, Pi.basisFun_apply] <;>
      simp only [Pi.single_apply] <;> split_ifs <;> simp_all]

/-- Coordinate identity for the complexified integral trace lattice.
Source: van Geemen, LNM 1594, §§5.7–5.10. -/
theorem weil_period_omegaC_basis_one (i : ι) :
    weil_period_omegaC (weil_period_basis (i, 1)) = -3 • weil_period_basis (i, 0) := by
  simp only [weil_period_basis, Module.Basis.baseChange_apply]
  change (1 : ℂ) ⊗ₜ[ℤ] weil_period_omega (Pi.basisFun ℤ (ι × Fin 2) (i, 1)) = _
  rw [show weil_period_omega (Pi.basisFun ℤ (ι × Fin 2) (i, 1)) =
      (-3 : ℤ) • Pi.basisFun ℤ (ι × Fin 2) (i, 0) by
    ext p
    rcases p with ⟨j, k⟩
    fin_cases k <;> simp [weil_period_omega, Pi.basisFun_apply] <;>
      simp only [Pi.single_apply] <;> split_ifs <;> simp_all]
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']

/-- Coordinate identity for the complexified integral trace lattice.
Source: van Geemen, LNM 1594, §§5.7–5.10. -/
theorem weil_period_pairing_basis (d : ι → ℤ) (i j : ι) (a b : Fin 2) :
    (weil_period_E d).baseChange ℂ (weil_period_basis (i, a)) (weil_period_basis (j, b)) =
      if i = j then if a = 0 ∧ b = 1 then d i else
        if a = 1 ∧ b = 0 then -d i else 0 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [weil_period_basis, weil_period_E, Pi.basisFun_apply] <;>
    simp only [Pi.single_apply] <;> split_ifs <;> simp_all <;> aesop



/-- Conjugation fixes every vector of the integral basis.
Source: complexification of a real lattice. -/
theorem weil_period_conj_basis (p : ι × Fin 2) :
    b2_conj (weil_period_Lattice ι) (weil_period_basis p) = weil_period_basis p := by
  simp only [weil_period_basis, Module.Basis.baseChange_apply]
  exact b2a_conj_incl _

/-- Conjugation exchanges the two quadratic eigenvalues.
Source: van Geemen, LNM 1594, §§5.7–5.10. -/
theorem weil_period_conj_eigen (r : ι → ℝ) (s : ℂ) (hs : s = 1 ∨ s = -1) (i : ι) :
    b2_conj (weil_period_Lattice ι) (weil_period_eigen r s i) =
      weil_period_eigen r (-s) i := by
  simp only [weil_period_eigen, b2a_conj_smul, map_add, weil_period_conj_basis]
  have hsqrt : (Real.sqrt 3 : ℂ) ≠ 0 := by positivity
  rcases hs with rfl | rfl <;>
    simp [map_inv₀, map_div₀, Complex.star_def] <;>
    congr 1 <;> field_simp [hsqrt, Complex.I_ne_zero] <;> simp [Complex.I_sq, div_eq_mul_inv]


/-- The normalized coordinates are quadratic eigenvectors.
Source: van Geemen, LNM 1594, §§5.7–5.10. -/
theorem weil_period_omegaC_eigen (r : ι → ℝ) (s : ℂ)
    (hs : s = 1 ∨ s = -1) (i : ι) :
    weil_period_omegaC (weil_period_eigen r s i) =
      (s * Complex.I * (Real.sqrt 3 : ℂ)) • weil_period_eigen r s i := by
  have hbasis : weil_period_omegaC (weil_period_basis (i, 1)) =
      (-3 : ℂ) • weil_period_basis (i, 0) := by
    rw [weil_period_omegaC_basis_one]
    module
  simp only [weil_period_eigen, map_smul, map_add, weil_period_omegaC_basis_zero, hbasis]
  have hr : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))
  have hsqrt : (Real.sqrt 3 : ℂ) ≠ 0 := by positivity
  have h0 : s / (Complex.I * (Real.sqrt 3 : ℂ)) * (-3) =
      s * Complex.I * (Real.sqrt 3 : ℂ) := by
    field_simp [hsqrt]
    rw [hr, Complex.I_sq]
    ring
  simp only [smul_add, smul_smul]
  rw [h0]
  rcases hs with rfl | rfl <;> field_simp [hsqrt] <;> module

/-- The trace pairing of eigenvectors retains the diagonal coefficients and normalization.
Source: van Geemen, LNM 1594, §§5.7–5.10. -/
theorem weil_period_pairing_eigen (d : ι → ℤ) (r : ι → ℝ)
    (s t : ℂ) (i j : ι) :
    (weil_period_E d).baseChange ℂ (weil_period_eigen r s i) (weil_period_eigen r t j) =
      if i = j then (r i : ℂ) ^ 2 * d i *
        ((t - s) / (Complex.I * (Real.sqrt 3 : ℂ))) else 0 := by
  simp only [weil_period_eigen, map_smul, LinearMap.smul_apply, map_add, smul_eq_mul]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [weil_period_pairing_basis d i j 0 0, weil_period_pairing_basis d i j 1 0,
    weil_period_pairing_basis d i j 0 1, weil_period_pairing_basis d i j 1 1]
  by_cases h : i = j
  · subst j
    simp only
    norm_num
    ring
  · simp [h]

#print axioms weil_period_omegaC_basis_zero
#print axioms weil_period_omegaC_basis_one
#print axioms weil_period_pairing_basis
#print axioms weil_period_conj_basis
#print axioms weil_period_conj_eigen
#print axioms weil_period_omegaC_eigen
#print axioms weil_period_pairing_eigen
end HodgeLean.Foundations.Program
