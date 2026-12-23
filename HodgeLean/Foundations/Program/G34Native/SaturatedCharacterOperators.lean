module

public import HodgeLean.Foundations.Program.G34Native.SaturatedCharacters

@[expose] public section

/-! # Operator compatibility of the normalized projector inclusion -/
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
variable {Λ : Type} [AddCommGroup Λ] [Module.IsTorsionFree ℤ Λ]
variable (a j : Λ →+ Λ) (N : ℕ) (ha : ∀ x, a (a x) = N • a x)
  (hc : ∀ x, a (j x) = j (a x))

/-- The scaled projector intertwines a commuting ambient operator with its restriction.
Source: Birkenhake–Lange, Complex Abelian Varieties, §§5.3, 12.1; the identity `aj = ja`. -/
theorem projectorLift_commutes (x : Λ) :
    projectorLift a N ha (j x) = saturatedImageOperator a j N hc (projectorLift a N ha x) :=
  Subtype.ext (hc x)

/-- Restriction of characters respects precomposition by a commuting operator.
Source: Bourbaki, Algebra, Ch. II, §2; Birkenhake–Lange, §12.1. -/
theorem saturatedCharacterRestriction_precomp (χ : Λ →+ ℚ) :
    saturatedCharacterRestriction a N (χ.comp j) =
      (saturatedCharacterRestriction a N χ).comp (saturatedImageOperator a j N hc) := by
  ext x
  rfl

/-- The normalized extension respects the dual quadratic action with the same denominator.
Source: Birkenhake–Lange, §§1.2, 12.1; Bourbaki, Algebra, Ch. II, §2. -/
theorem saturatedCharacterExtension_precomp (χ : projectorLattice a N →+ ℚ) :
    saturatedCharacterExtension a N ha (χ.comp (saturatedImageOperator a j N hc)) =
      (saturatedCharacterExtension a N ha χ).comp j := by
  ext x
  change (N : ℚ)⁻¹ * χ (saturatedImageOperator a j N hc (projectorLift a N ha x)) =
    (N : ℚ)⁻¹ * χ (projectorLift a N ha (j x))
  rw [projectorLift_commutes a j N ha hc]

#print axioms projectorLift_commutes
#print axioms saturatedCharacterRestriction_precomp
#print axioms saturatedCharacterExtension_precomp
end HodgeLean.Foundations.Program.G34Native
