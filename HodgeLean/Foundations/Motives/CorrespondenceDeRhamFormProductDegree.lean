module

public import HodgeLean.Adapters.CupFilteredDeRhamProofs

@[expose] public section

/-! # Degrees of actual algebraic de Rham form products
-/
noncomputable section
open CategoryTheory
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000
set_option maxRecDepth 4000

/-- Multiplication in the actual de Rham exterior algebra adds the two form degrees. -/
theorem deRhamForm_mul_mem {A : Type} [CommRing A] [Algebra ℂ A]
    {p q : ℕ} (a : Algebra.DeRham.Form ℂ A p) (b : Algebra.DeRham.Form ℂ A q) :
    (a : Algebra.DeRham.ExtAlg ℂ A) * (b : Algebra.DeRham.ExtAlg ℂ A) ∈
      ⋀[A]^(p + q) Ω[A⁄ℂ] := by
  rw [ExteriorAlgebra.exteriorPower, pow_add]
  exact Submodule.mul_mem_mul a.2 b.2

end HodgeLean.Foundations.Motives
