module

public import HodgeLean.Foundations.Program.WeilPeriod.WeilMarkedTorus

@[expose] public section

/-! Integral trace lattices in arbitrary finite rank. -/

noncomputable section
open scoped TensorProduct
namespace HodgeLean.Foundations.Program
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Coordinates `a + bω` for the lattice ℤ[ω]^ι, ω² = −3.
Source: van Geemen, LNM 1594, §5.10 (choice of a lattice). -/
abbrev weil_period_Lattice (ι : Type) := (ι × Fin 2) → ℤ
example : Module.Free ℤ (weil_period_Lattice ι) := inferInstance

/-- Inclusion in the rational Hermitian space in the basis `1, ω`.
Source: van Geemen, LNM 1594, §5.10; `QuadraticAlgebra`. -/
def weil_period_rat (x : (weil_period_Lattice ι)) : ι → QuadraticAlgebra ℚ (-3) 0 :=
  fun i => ⟨x (i, 0), x (i, 1)⟩
example (x : (weil_period_Lattice ι)) (i : ι) : (weil_period_rat x i).re = x (i, 0) := rfl

/-- Multiplication by ω on the integral lattice.
Source: `WeilHermitian.WithJ`, ω² = −3. -/
def weil_period_omega : weil_period_Lattice ι →ₗ[ℤ] weil_period_Lattice ι where
  toFun x := fun p => if p.2 = 0 then -3 * x (p.1, 1) else x (p.1, 0)
  map_add' x y := by ext p; split <;> simp_all [mul_add]
  map_smul' c x := by ext p; split <;> simp_all <;> ring
example (x : (weil_period_Lattice ι)) (i : ι) : weil_period_omega x (i, 0) = -3 * x (i, 1) := by
  simp [weil_period_omega]

/-- The integral trace pairing: the ω coefficient of H, hence Tr(H/(2ω)).
Source: van Geemen, LNM 1594, §5.10; `WeilHermitian.im_weilHermitian`. -/
def weil_period_E (d : ι → ℤ) : LinearMap.BilinForm ℤ (weil_period_Lattice ι) where
  toFun x :=
    { toFun := fun y => ∑ i, d i * (x (i, 0) * y (i, 1) - x (i, 1) * y (i, 0))
      map_add' := by
        intro y z
        simp only [Pi.add_apply]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      map_smul' := by
        intro c y
        change (∑ i, d i * (x (i, 0) * (c * y (i, 1)) -
          x (i, 1) * (c * y (i, 0)))) = c * _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    change (∑ i, d i * ((x (i, 0) + y (i, 0)) * z (i, 1) -
      (x (i, 1) + y (i, 1)) * z (i, 0))) = _ + _
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro y
    change (∑ i, d i * ((c * x (i, 0)) * y (i, 1) -
      (c * x (i, 1)) * y (i, 0))) = c * _
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

example (d : ι → ℤ) (x y : (weil_period_Lattice ι)) : weil_period_E d x y =
    ∑ i, d i * (x (i, 0) * y (i, 1) - x (i, 1) * y (i, 0)) := rfl

/-- Complexified integral basis.
Source: Mathlib `Module.Basis.baseChange`. -/
def weil_period_basis := (Pi.basisFun ℤ (ι × Fin 2)).baseChange ℂ
example (p : ι × Fin 2) : weil_period_basis p =
    (1 : ℂ) ⊗ₜ[ℤ] (Pi.basisFun ℤ (ι × Fin 2) p) := by
  exact Module.Basis.baseChange_apply ℂ (Pi.basisFun ℤ (ι × Fin 2)) p



/-- Multiplication by the quadratic generator squares to minus three in every rank.
Source: multiplication in ℤ[√−3]. -/
theorem weil_period_omega_square :
    (weil_period_omega (ι := ι)).comp weil_period_omega = (-3 : ℤ) • LinearMap.id := by
  ext x p
  rcases p with ⟨i, j⟩
  fin_cases j <;> simp [weil_period_omega, LinearMap.comp_apply]

/-- The integral form is alternating for arbitrary diagonal coefficients.
Source: van Geemen, LNM 1594, §5.10 (trace polarization). -/
theorem weil_period_E_alternating (d : ι → ℤ) (x : weil_period_Lattice ι) :
    weil_period_E d x x = 0 := by
  change (∑ i, d i * (x (i, 0) * x (i, 1) - x (i, 1) * x (i, 0))) = 0
  apply Finset.sum_eq_zero
  intro i _
  ring

/-- The integral quadratic action preserves the alternating form.
Source: van Geemen, LNM 1594, §5.10; the trace of a Hermitian form. -/
theorem weil_period_E_omega (d : ι → ℤ) (x y : weil_period_Lattice ι) :
    weil_period_E d (weil_period_omega x) y =
      -weil_period_E d x (weil_period_omega y) := by
  change (∑ i, d i * (_ * _ - _ * _)) = -(∑ i, d i * (_ * _ - _ * _))
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [weil_period_omega]
  ring

/-- The lattice has twice as many integral coordinates as quadratic coordinates.
Source: the integral basis (1, √−3) of ℤ[√−3]. -/
theorem weil_period_lattice_rank :
    Module.finrank ℤ (weil_period_Lattice ι) = 2 * Fintype.card ι := by
  simp [weil_period_Lattice, Module.finrank_fintype_fun_eq_card, Nat.mul_comm]

/-- The integral pairing equals the trace of the rational diagonal Hermitian form.
Source: van Geemen, LNM 1594, §5.10, Tr(H/(2√−3)). -/
theorem weil_period_trace_pairing (d : ι → ℤ) (x y : weil_period_Lattice ι) :
    (weil_period_E d x y : ℚ) = QuadraticAlgebra.trace
      (HermitianForm.diagForm (a := -3) (b := 0) (fun i => (d i : ℚ))
        (weil_period_rat x) (weil_period_rat y) / (2 * QuadraticAlgebra.omega)) := by
  have hinv : ((2 * QuadraticAlgebra.omega)⁻¹ : QuadraticAlgebra ℚ (-3) 0) =
      ⟨0, -1 / 6⟩ := by
    ext <;> norm_num [QuadraticAlgebra.inv_def, QuadraticAlgebra.norm,
      QuadraticAlgebra.re_one, QuadraticAlgebra.im_one,
      QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat]
  rw [div_eq_mul_inv, hinv]
  simp [weil_period_E, HermitianForm.diagForm_apply, weil_period_rat,
    QuadraticAlgebra.trace_def, Finset.sum_mul]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

#print axioms weil_period_trace_pairing
#print axioms weil_period_omega_square
#print axioms weil_period_E_alternating
#print axioms weil_period_E_omega
#print axioms weil_period_lattice_rank
end HodgeLean.Foundations.Program
