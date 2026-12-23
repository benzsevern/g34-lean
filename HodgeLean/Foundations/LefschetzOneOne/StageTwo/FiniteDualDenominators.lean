module

public import Mathlib.LinearAlgebra.Matrix.Integer
public import Mathlib.LinearAlgebra.Basis.Defs

@[expose] public section

/-! Denominators of rational functionals on finite integral free modules. -/
noncomputable section
set_option maxHeartbeats 200000
namespace HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular

/-- A rational functional on a finite integral free module has a nonzero integral multiple.
Source: Hatcher, Algebraic Topology, §3.A, change of coefficients. -/
theorem finite_dual_denominators {ι M : Type*} [Fintype ι]
    [AddCommGroup M] [Module ℤ M] (b : Module.Basis ι ℤ M) (φ : M →ₗ[ℤ] ℚ) :
    ∃ N : ℕ, N ≠ 0 ∧ ∃ ψ : M →ₗ[ℤ] ℤ,
      ∀ m, (ψ m : ℚ) = N • φ m := by
  let A : Matrix ι Unit ℚ := fun i _ => φ (b i)
  let ψ : M →ₗ[ℤ] ℤ := b.constr ℤ (fun i => A.num i ())
  refine ⟨A.den, A.den_ne_zero, ψ, ?_⟩
  have h : (Int.castAddHom ℚ).toIntLinearMap.comp ψ = A.den • φ := by
    apply b.ext
    intro i
    change (ψ (b i) : ℚ) = A.den • φ (b i)
    simp only [ψ, Module.Basis.constr_basis]
    have he := A.num_div_den i ()
    rw [div_eq_iff (Nat.cast_ne_zero.mpr A.den_ne_zero)] at he
    simpa only [A, nsmul_eq_mul, mul_comm] using he
  intro m
  exact LinearMap.congr_fun h m

#print axioms finite_dual_denominators
end HodgeLean.Foundations.LefschetzOneOne.StageTwo.IntegralSingular
