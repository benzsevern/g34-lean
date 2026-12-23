module

public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # Rational characters of an integral projector image

The normalization is retained: an integral operator `a` with `a² = N a`
gives an inclusion of rational characters of `a(Λ)` by division by `N`.
-/

noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

variable {Λ : Type*} [AddCommGroup Λ]

/-- Restriction of rational characters to the actual image lattice.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., §§1.1–1.2. -/
def imageCharacterRestriction (a : Λ →+ Λ) : (Λ →+ ℚ) →ₗ[ℚ] (a.range →+ ℚ) where
  toFun χ := χ.comp a.range.subtype
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Extension through `a/N`, with the specified denominator.
Source: Birkenhake–Lange, §§5.3, 12.1 (rational idempotents). -/
def imageCharacterExtension (a : Λ →+ Λ) (N : ℕ) : (a.range →+ ℚ) →ₗ[ℚ] (Λ →+ ℚ) where
  toFun χ := (N : ℚ)⁻¹ • χ.comp a.rangeRestrict
  map_add' _ _ := by ext; simp only [AddMonoidHom.smul_apply, AddMonoidHom.add_apply,
    AddMonoidHom.comp_apply, smul_add]
  map_smul' _ _ := by ext; simp only [AddMonoidHom.smul_apply, AddMonoidHom.comp_apply,
    RingHom.id_apply, smul_smul, mul_comm]

example (a : Λ →+ Λ) (N : ℕ) (χ : a.range →+ ℚ) (x : Λ) :
    imageCharacterExtension a N χ x = (N : ℚ)⁻¹ * χ (a.rangeRestrict x) := rfl

/-- Restricting the normalized extension recovers the original character.
Source: Birkenhake–Lange, §§5.3, 12.1; `a² = N a`. -/
theorem restriction_extension (a : Λ →+ Λ) (N : ℕ) (hN : N ≠ 0)
    (ha : ∀ x, a (a x) = N • a x) (χ : a.range →+ ℚ) :
    imageCharacterRestriction a (imageCharacterExtension a N χ) = χ := by
  have hn : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  ext x
  have hx : a.rangeRestrict (x : Λ) = N • x := by
    apply Subtype.ext
    obtain ⟨y, hy⟩ := x.property
    change a (x : Λ) = N • (x : Λ)
    rw [← hy, ha]
  change (N : ℚ)⁻¹ * χ (a.rangeRestrict (x : Λ)) = χ x
  rw [hx, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hn, one_mul]

/-- The H¹ image identification uses the same normalized extension and its inverse.
Source: Birkenhake–Lange, §§1.1–1.2, 12.1. -/
def imageCharacterEquiv (a : Λ →+ Λ) (N : ℕ) (hN : N ≠ 0)
    (ha : ∀ x, a (a x) = N • a x) :
    (a.range →+ ℚ) ≃ₗ[ℚ] LinearMap.range (imageCharacterExtension a N) :=
  LinearEquiv.ofInjective (imageCharacterExtension a N)
    (Function.LeftInverse.injective (restriction_extension a N hN ha))

/-- The extension image is exactly the `N`-eigenspace of precomposition by `a`.
Source: Birkenhake–Lange, §12.1 (the image of a rational idempotent on H¹). -/
theorem mem_extension_range_iff (a : Λ →+ Λ) (N : ℕ) (hN : N ≠ 0)
    (ha : ∀ x, a (a x) = N • a x) (χ : Λ →+ ℚ) :
    χ ∈ LinearMap.range (imageCharacterExtension a N) ↔
      ∀ x, χ (a x) = N • χ x := by
  have hn : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  constructor
  · rintro ⟨ψ, rfl⟩ x
    have hx : a.rangeRestrict (a x) = N • a.rangeRestrict x := Subtype.ext (ha x)
    change (N : ℚ)⁻¹ * ψ (a.rangeRestrict (a x)) =
      N • ((N : ℚ)⁻¹ * ψ (a.rangeRestrict x))
    rw [hx, map_nsmul]
    simp only [← Nat.cast_smul_eq_nsmul ℚ, smul_eq_mul]
    ring
  · intro hχ
    refine ⟨imageCharacterRestriction a χ, ?_⟩
    ext x
    change (N : ℚ)⁻¹ * χ (a x) = χ x
    rw [hχ, ← Nat.cast_smul_eq_nsmul ℚ, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hn, one_mul]

end HodgeLean.Foundations.Program.G34Native
