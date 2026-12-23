module

public import HodgeLean.Foundations.Library.Algebra.OrderedExteriorProduct

@[expose] public section

/-! # Cancellation of determinant characters on complementary exterior products -/
noncomputable section
namespace HodgeLean.Foundations
open Program
variable {M : Type*} [AddCommGroup M] [Module ℂ M] {r : ℕ}
  {N : Fin r → Type*} [∀ j, AddCommGroup (N j)] [∀ j, Module ℂ (N j)]

/-- A target determinant and complementary determinants cancel on their actual ordered
exterior product when their units satisfy the same character certificate.
Source: G34 v1.5, Proposition 4.6, step 2; `g32c_factorAction_gammaAbs`. -/
theorem complementaryProduct_invariant
    (uM : Module.End ℂ M) (uN : ∀ j, Module.End ℂ (N j))
    (w : ExteriorAlgebra ℂ M) (Z : ∀ j, ExteriorAlgebra ℂ (N j))
    (a : ℂˣ) (b : Fin r → ℂˣ) (ha : a = ∏ j, b j)
    (hw : ExteriorAlgebra.map uM w = (a : ℂ) • w)
    (hZ : ∀ j, ExteriorAlgebra.map (uN j) (Z j) = ((b j : ℂ)⁻¹) • Z j) :
    g32c_factorAction uM uN (g32c_gammaAbs w Z) = g32c_gammaAbs w Z := by
  rw [g32c_factorAction_gammaAbs, hw]
  simp_rw [hZ]
  rw [g32c_gammaAbs_smul]
  have hscalar : (a : ℂ) * ∏ j, (b j : ℂ)⁻¹ = 1 := by
    rw [Finset.prod_inv_distrib, ← Units.coe_prod, ← ha]
    exact mul_inv_cancel₀ (Units.ne_zero a)
  rw [hscalar, one_smul]

end HodgeLean.Foundations
