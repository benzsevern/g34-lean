module

public import HodgeLean.Foundations.HermitianClassC6
public import Mathlib.LinearAlgebra.Basis.Prod

@[expose] public section

/-! Determinant bookkeeping for the balanced Hermitian splitting induction. -/
noncomputable section
open HodgeLean.Foundations.HermitianForm
namespace HodgeLean.Foundations.HermitianClass

/-- Splitting a normalized hyperbolic pair multiplies the determinant norm class by [-1].
Source: Landherr, Abh. Math. Sem. Hamburg 11 (1936), 245–248;
the determinant of an orthogonal direct sum. -/
theorem weil_hyperbolic_determinant (W V : Type*) [AddCommGroup W] [AddCommGroup V]
    [Module (QuadraticAlgebra ℚ (-3) 0) W] [Module (QuadraticAlgebra ℚ (-3) 0) V]
    [FiniteDimensional (QuadraticAlgebra ℚ (-3) 0) W]
    [FiniteDimensional (QuadraticAlgebra ℚ (-3) 0) V]
    (h : W →ₗ⋆[QuadraticAlgebra ℚ (-3) 0] W →ₗ[QuadraticAlgebra ℚ (-3) 0]
      QuadraticAlgebra ℚ (-3) 0) (hh : h.IsSymm) (hn : h.Nondegenerate)
    (hV : V →ₗ⋆[QuadraticAlgebra ℚ (-3) 0] V →ₗ[QuadraticAlgebra ℚ (-3) 0]
      QuadraticAlgebra ℚ (-3) 0) (hhV : hV.IsSymm) (hnV : hV.Nondegenerate)
    (e : W ≃ₗ[QuadraticAlgebra ℚ (-3) 0]
      (QuadraticAlgebra ℚ (-3) 0 × QuadraticAlgebra ℚ (-3) 0 × V))
    (he : ∀ x y, h x y = star (e x).1 * (e y).1 -
      star (e x).2.1 * (e y).2.1 + hV (e x).2.2 (e y).2.2) :
    detClass h hh hn = ((-1 : ℚˣ) : ℚˣ ⧸ normSubgroup (QuadraticAlgebra ℚ (-3) 0)) *
      detClass hV hhV hnV := by
  let K := QuadraticAlgebra ℚ (-3) 0
  let bV := Module.finBasis K V
  let bK := Module.Basis.singleton Unit K
  let b := (bK.prod (bK.prod bV)).map e.symm
  let G := Matrix.fromBlocks (1 : Matrix Unit Unit K) 0 0
    (Matrix.fromBlocks (-1 : Matrix Unit Unit K) 0 0 (LinearMap.toMatrix₂ bV bV hV))
  have hmat : LinearMap.toMatrix₂ b b h = G := by
    apply Matrix.ext
    intro i j
    rw [LinearMap.toMatrix₂_apply, he]
    cases i with
    | inl i =>
      cases j with
      | inl j => simp [b, bK, G, Matrix.one_apply]
      | inr j => cases j <;> simp [b, bK, G, Matrix.one_apply]
    | inr i =>
      cases i with
      | inl i =>
        cases j with
        | inl j => simp [b, bK, G, Matrix.one_apply]
        | inr j => cases j <;> simp [b, bK, G, Matrix.one_apply]
      | inr i =>
        cases j with
        | inl j => simp [b, bK, G, Matrix.one_apply]
        | inr j => cases j <;> simp [b, bK, G, Matrix.one_apply, LinearMap.toMatrix₂_apply]
  have hgram : gramDetℚ h b = -gramDetℚ hV bV := by
    simp [gramDetℚ, gramDet, hmat, G, Matrix.det_fromBlocks_zero₂₁]
  rw [detClass_eq hh hn b, detClass_eq hhV hnV bV, ← QuotientGroup.mk_mul]
  congr 1
  apply Units.ext
  simpa using hgram

#print axioms weil_hyperbolic_determinant
end HodgeLean.Foundations.HermitianClass
