module

public import HodgeLean.Foundations.Program.G34Native.SaturatedProjector

@[expose] public section

/-! # Rational H¹ characters of the saturated projector lattice -/

noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
variable {Λ : Type} [AddCommGroup Λ] [Module.IsTorsionFree ℤ Λ]
variable (a : Λ →+ Λ) (N : ℕ) (ha : ∀ x, a (a x) = N • a x)

/-- Restriction from curve periods to the saturated projector lattice.
Source: Birkenhake–Lange, Complex Abelian Varieties, 2nd ed., §§1.1–1.2, 12.1. -/
def saturatedCharacterRestriction : (Λ →+ ℚ) →ₗ[ℚ] (projectorLattice a N →+ ℚ) where
  toFun χ := χ.comp (projectorLattice a N).subtype.toAddMonoidHom
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The H¹ inclusion defined using the original scaled projector and its denominator.
Source: Birkenhake–Lange, §§1.2, 12.1. -/
def saturatedCharacterExtension : (projectorLattice a N →+ ℚ) →ₗ[ℚ] (Λ →+ ℚ) where
  toFun χ := (N : ℚ)⁻¹ • χ.comp (projectorLift a N ha)
  map_add' _ _ := by ext; simp only [AddMonoidHom.smul_apply, AddMonoidHom.add_apply,
    AddMonoidHom.comp_apply, smul_add]
  map_smul' _ _ := by ext; simp only [AddMonoidHom.smul_apply, AddMonoidHom.comp_apply,
    RingHom.id_apply, smul_smul, mul_comm]

/-- Restriction is the inverse of the normalized H¹ inclusion on the saturated lattice.
Source: Birkenhake–Lange, §12.1; `projectorLift_subtype`. -/
theorem saturatedCharacters_retract (hN : N ≠ 0) (χ : projectorLattice a N →+ ℚ) :
    saturatedCharacterRestriction a N (saturatedCharacterExtension a N ha χ) = χ := by
  have hn : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  ext x
  change (N : ℚ)⁻¹ * χ (projectorLift a N ha x) = χ x
  rw [projectorLift_subtype, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

/-- Rational characters of the saturated lattice identified with the image on curve periods.
Source: Birkenhake–Lange, §§1.2, 12.1. -/
def saturatedCharacterEquiv (hN : N ≠ 0) :
    (projectorLattice a N →+ ℚ) ≃ₗ[ℚ] LinearMap.range (saturatedCharacterExtension a N ha) :=
  LinearEquiv.ofInjective (saturatedCharacterExtension a N ha)
    (Function.LeftInverse.injective (saturatedCharacters_retract a N ha hN))

/-- The H¹ image consists exactly of the characters with the specified projector eigenvalue.
Source: Birkenhake–Lange, §12.1. -/
theorem mem_saturatedCharacterRange_iff (hN : N ≠ 0) (χ : Λ →+ ℚ) :
    χ ∈ LinearMap.range (saturatedCharacterExtension a N ha) ↔
      ∀ x, χ (a x) = N • χ x := by
  have hn : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  constructor
  · rintro ⟨ψ, rfl⟩ x
    have hx : projectorLift a N ha (a x) = N • projectorLift a N ha x := Subtype.ext (ha x)
    change (N : ℚ)⁻¹ * ψ (projectorLift a N ha (a x)) =
      N • ((N : ℚ)⁻¹ * ψ (projectorLift a N ha x))
    rw [hx, map_nsmul]
    simp only [← Nat.cast_smul_eq_nsmul ℚ, smul_eq_mul]
    ring
  · intro hχ
    refine ⟨saturatedCharacterRestriction a N χ, ?_⟩
    ext x
    change (N : ℚ)⁻¹ * χ (a x) = χ x
    rw [hχ, ← Nat.cast_smul_eq_nsmul ℚ, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hn, one_mul]

end HodgeLean.Foundations.Program.G34Native
