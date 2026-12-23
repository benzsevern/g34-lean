module

public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Data.Rat.Cast.Order

@[expose] public section

/-! # Extending a signed pairing equation from an integral lattice -/
noncomputable section
open scoped TensorProduct
namespace HodgeLean.Foundations.Program.G34Native

/-- Values on a rationally spanning integral image determine a rational bilinear
pairing, including its specified scale.
Source: Bourbaki, Algebra, Ch. II, §§2–3, linear extension from generators. -/
theorem rationalPairing_eq_of_integral_values
    {L V : Type*} [AddCommGroup V] [Module ℚ V]
    (i : L → V) (hi : Submodule.span ℚ (Set.range i) = ⊤)
    (A B : LinearMap.BilinForm ℚ V) (c : ℚ)
    (h : ∀ x y, A (i x) (i y) = c * B (i x) (i y)) : A = c • B := by
  apply LinearMap.ext_on_range hi
  intro x
  apply LinearMap.ext_on_range hi
  intro y
  exact h x y

/-- Integral pure tensors with first coordinate one span the rationalization.
Source: Bourbaki, Algebra, Ch. II, §3, extension of scalars. -/
theorem rationalizedLattice_span (L : Type*) [AddCommGroup L] [Module ℤ L] :
    Submodule.span ℚ (Set.range (fun x : L ↦ (1 : ℚ) ⊗ₜ[ℤ] x)) = ⊤ := by
  apply top_unique
  intro u hu
  clear hu
  induction u using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | tmul q x =>
      have hx : (1 : ℚ) ⊗ₜ[ℤ] x ∈
          Submodule.span ℚ (Set.range (fun x : L ↦ (1 : ℚ) ⊗ₜ[ℤ] x)) :=
        Submodule.subset_span (Set.mem_range_self x)
      simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using
        Submodule.smul_mem (Submodule.span ℚ (Set.range (fun x : L ↦ (1 : ℚ) ⊗ₜ[ℤ] x))) q hx
  | add x y hx hy => exact Submodule.add_mem _ hx hy

/-- Equality on integral periods extends to all rational periods with the same
scale; no finiteness, freeness, or choice of a lattice basis is needed.
Source: Bourbaki, Algebra, Ch. II, §§2–3. -/
theorem rationalizedPairing_eq_of_integral_values
    (L : Type*) [AddCommGroup L] [Module ℤ L]
    (A B : LinearMap.BilinForm ℚ (ℚ ⊗[ℤ] L)) (c : ℚ)
    (h : ∀ x y : L, A ((1 : ℚ) ⊗ₜ[ℤ] x) ((1 : ℚ) ⊗ₜ[ℤ] y) =
      c * B ((1 : ℚ) ⊗ₜ[ℤ] x) ((1 : ℚ) ⊗ₜ[ℤ] y)) : A = c • B :=
  rationalPairing_eq_of_integral_values _ (rationalizedLattice_span L) A B c h

#print axioms rationalPairing_eq_of_integral_values
#print axioms rationalizedLattice_span
#print axioms rationalizedPairing_eq_of_integral_values
end HodgeLean.Foundations.Program.G34Native
