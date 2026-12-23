module

public import HodgeLean.Foundations.Program.G34Native.FactorIntersectionColumns
public import HodgeLean.Foundations.Program.G34Native.RationalPairingExtension

@[expose] public section

/-! # Rational spanning by the original integral pairing rows -/
set_option maxHeartbeats 200000
noncomputable section
open HodgeLean.RealDefs HodgeLean.Adapters
open scoped TensorProduct
namespace HodgeLean.Foundations.Program.G34Native

/-- Integral rows of a nondegenerate finite free integral pairing span all its
rational characters; a unimodularity premise is unnecessary.
Source: Bourbaki, Algebra, Ch. IX, §1; rational extension of a nondegenerate form. -/
theorem integralPairingRows_span
    (L : Type) [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
    (Q : LinearMap.BilinForm ℤ L)
    (hQ : ∀ x, (∀ y, Q x y = 0) → x = 0) :
    Submodule.span ℚ (Set.range (fun x : L =>
      (Int.castAddHom ℚ).comp (Q x).toAddMonoidHom)) = ⊤ := by
  let f : (ℚ ⊗[ℤ] L) →ₗ[ℚ] (L →+ ℚ) :=
    (b60b_addHomLinearEquiv L).symm.toLinearMap.comp (b2b_flat L Q)
  have hf : Function.Surjective f :=
    (b60b_addHomLinearEquiv L).symm.surjective.comp (b2bpol_flat_bijective L Q hQ).2
  have hrow (x : L) : f ((1 : ℚ) ⊗ₜ[ℤ] x) =
      (Int.castAddHom ℚ).comp (Q x).toAddMonoidHom := by
    ext y
    change b2b_flat L Q ((1 : ℚ) ⊗ₜ[ℤ] x) y = (Q x y : ℚ)
    simp [b2b_flat]
  apply top_unique
  intro u hu
  clear hu
  obtain ⟨v, rfl⟩ := hf u
  induction v using TensorProduct.induction_on with
  | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
  | tmul q x =>
      have hx := Submodule.subset_span (R := ℚ)
        (Set.mem_range_self (f := fun x : L => (Int.castAddHom ℚ).comp (Q x).toAddMonoidHom) x)
      have he : q ⊗ₜ[ℤ] x = q • ((1 : ℚ) ⊗ₜ[ℤ] x) := by
        simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [he, map_smul, hrow]
      exact Submodule.smul_mem _ q hx
  | add x y hx hy =>
      simpa only [map_add] using Submodule.add_mem _ hx hy

end HodgeLean.Foundations.Program.G34Native
