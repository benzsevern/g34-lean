module

public import HodgeLean.Foundations.Program.G34Native.SaturatedCharacters
public import Mathlib.LinearAlgebra.BilinearForm.Basic

@[expose] public section

/-! # Normalized characters of a self-adjoint saturated projector -/
set_option maxHeartbeats 200000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Extending a row of the restricted pairing by the normalized projector gives
that same row on the ambient lattice, with coefficient one.
Source: Birkenhake–Lange, Complex Abelian Varieties, §§5.3, 12.1; self-adjoint projectors. -/
theorem saturatedCharacterExtension_pairing_row
    {Λ : Type} [AddCommGroup Λ] [Module.IsTorsionFree ℤ Λ]
    (a : Λ →+ Λ) (N : ℕ) (ha : ∀ x, a (a x) = N • a x) (hN : N ≠ 0)
    (Q : LinearMap.BilinForm ℤ Λ)
    (hadj : ∀ x y, Q (a x) y = Q x (a y))
    (x : projectorLattice a N) (y : Λ) :
    saturatedCharacterExtension a N ha
      ((Int.castAddHom ℚ).comp
        (((Q x).comp (projectorLattice a N).subtype).toAddMonoidHom)) y =
      (Q x y : ℚ) := by
  have hx : a x = N • (x : Λ) := (mem_projectorLattice a N x).mp x.property
  have hxy : Q x (a y) = N • Q x y := by
    rw [← hadj, hx]
    exact congrArg (fun f : Λ →ₗ[ℤ] ℤ => f y) (map_nsmul Q N (x : Λ))
  change (N : ℚ)⁻¹ * (Q x (a y) : ℤ) = _
  rw [hxy]
  simp only [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN), one_mul]

end HodgeLean.Foundations.Program.G34Native
