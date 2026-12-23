module

public import HodgeLean.Foundations.Motives.CorrespondenceDeRhamFormProduct

@[expose] public section

/-! # Multiplication of actual constant algebraic zero-forms
-/
noncomputable section
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- Multiplication of constant algebraic zero-forms multiplies their actual scalar values. -/
theorem deRhamFormProduct_constants (A : Type) [CommRing A] [Algebra ℂ A] (a b : ℂ) :
    deRhamFormProduct A 0 0 (Algebra.DeRham.ofConstant ℂ A a) (Algebra.DeRham.ofConstant ℂ A b) =
      Algebra.DeRham.ofConstant ℂ A (a * b) := by
  apply Subtype.ext
  change (Algebra.DeRham.mk ℂ A 0 (algebraMap ℂ A a) Fin.elim0 : Algebra.DeRham.ExtAlg ℂ A) *
      (Algebra.DeRham.mk ℂ A 0 (algebraMap ℂ A b) Fin.elim0 : Algebra.DeRham.ExtAlg ℂ A) =
    (Algebra.DeRham.mk ℂ A 0 (algebraMap ℂ A (a * b)) Fin.elim0 : Algebra.DeRham.ExtAlg ℂ A)
  rw [Algebra.DeRham.coe_mk, Algebra.DeRham.coe_mk, Algebra.DeRham.coe_mk]
  simp only [ExteriorAlgebra.ιMulti_zero_apply, Algebra.smul_def, mul_one, map_mul]

end HodgeLean.Foundations.Motives
