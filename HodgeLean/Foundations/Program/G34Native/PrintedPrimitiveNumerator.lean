module

public import HodgeLean.Foundations.Program.G34Native.IntegralCharacterNumerator
public import HodgeLean.Foundations.Program.G34Native.PrintedPairedSelector
public import HodgeLean.Foundations.Program.G34Native.ReflectionSelectorProduct

@[expose] public section

/-! # The fixed integral primitive numerator from the printed character pair -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- One denominator shared by the actual inverse character pair.
Source: Serre, Linear Representations of Finite Groups, §6; finite denominator clearing. -/
def printedCharacterDenominator : ℕ := printedCharacter_integral_numerator.choose

/-- The selected normalization is nonzero.
Source: `printedCharacter_integral_numerator`. -/
theorem printedCharacterDenominator_ne_zero : printedCharacterDenominator ≠ 0 :=
  printedCharacter_integral_numerator.choose_spec.1

/-- Integral coefficients for that same character pair and denominator.
Source: Serre, §6; `printedCharacter_integral_numerator`. -/
def printedCharacterNumerator : PrintedReflectionGroup → ℤ :=
  printedCharacter_integral_numerator.choose_spec.2.choose

/-- The chosen integral coefficients retain the exact original character equality.
Source: `printedCharacter_integral_numerator`. -/
theorem printedCharacterNumerator_cast (g : PrintedReflectionGroup) :
    (printedCharacterNumerator g : ℂ) = (printedCharacterDenominator : ℂ) *
      (LinearMap.trace ℂ (Fin 6 → ℂ) (printedRepresentation g⁻¹) +
        star (LinearMap.trace ℂ (Fin 6 → ℂ) (printedRepresentation g⁻¹))) :=
  printedCharacter_integral_numerator.choose_spec.2.choose_spec g

/-- The fixed primitive numerator: six times the paired character numerator, followed by
`1 - s₀`. Its coefficients are independent of the cover index.
Source: Serre, §6; G34 v1.5, Lemma 9.1 and Appendix A. -/
def printedPrimitiveCoefficient (g : PrintedReflectionGroup) : ℤ :=
  6 * (printedCharacterNumerator g - printedCharacterNumerator (g * printedGenerator 0))

/-- The positive integral normalization expected for the rank-one primitive numerator.
Source: Serre, §6; `(1 - s₀)² = 2(1 - s₀)`. -/
def printedPrimitiveDenominator : ℕ :=
  2 * printedCharacterDenominator * Fintype.card PrintedReflectionGroup

/-- The fixed primitive normalization is nonzero.
Source: nonzero group order and `printedCharacterDenominator_ne_zero`. -/
theorem printedPrimitiveDenominator_ne_zero : printedPrimitiveDenominator ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero (by decide) printedCharacterDenominator_ne_zero)
    Fintype.card_ne_zero

/-- Evaluation of the character numerator in any target representation.
Source: Serre, §6, the rational character selector. -/
theorem printedCharacterNumerator_action {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (τ : Representation ℂ PrintedReflectionGroup V) :
    (∑ g, (printedCharacterNumerator g : ℂ) • τ g) =
      (printedCharacterDenominator : ℂ) • pairedCharacterAction printedRepresentation τ := by
  rw [pairedCharacterAction_sum]
  simp only [printedCharacterNumerator_cast, mul_smul, Finset.smul_sum]

/-- Evaluation retains the reflection factor and the same normalization in every representation.
Source: Serre, §6; `reflection_selector_product`. -/
theorem printedPrimitiveCoefficient_action {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (τ : Representation ℂ PrintedReflectionGroup V) :
    (∑ g, (printedPrimitiveCoefficient g : ℂ) • τ g) =
      (printedCharacterDenominator : ℂ) •
        (((6 : ℂ) • pairedCharacterAction printedRepresentation τ) *
          (1 - τ (printedGenerator 0))) := by
  have hs : printedGenerator 0 * printedGenerator 0 = 1 := by
    rw [← pow_two, printedGenerator_sq]
  calc
    _ = (6 : ℂ) • ((∑ g, (printedCharacterNumerator g : ℂ) • τ g) *
        (1 - τ (printedGenerator 0))) := by
      rw [← reflection_selector_product τ (fun g ↦ (printedCharacterNumerator g : ℂ)) _ hs]
      simp only [printedPrimitiveCoefficient, Int.cast_mul, Int.cast_sub, Int.cast_ofNat,
        mul_smul, Finset.smul_sum]
    _ = _ := by
      rw [printedCharacterNumerator_action]
      simp only [smul_mul_assoc, smul_smul]
      congr 1
      ring

local instance primitiveNumeratorIrreducible : printedRepresentation.IsIrreducible :=
  printedRepresentation_irreducible

/-- The integral primitive numerator annihilates the unwanted irreducible constituents
in the sense required by `CurveFactorData.kills_other`.
Source: Serre, §§2.6, 6; character orthogonality. -/
theorem printedPrimitiveCoefficient_kills_other (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (τ : Representation ℂ PrintedReflectionGroup V)
    (hτ : τ.IsIrreducible)
    (h : ∀ f : Representation.IntertwiningMap τ printedRepresentation, f = 0)
    (hb : ∀ f : Representation.IntertwiningMap τ
      (HurwitzPrymRex_barRep printedRepresentation), f = 0) :
    ∑ g, (printedPrimitiveCoefficient g : ℂ) • τ g = 0 := by
  letI := hτ
  rw [printedPrimitiveCoefficient_action,
    pairedCharacterAction_kills_other printedRepresentation τ h hb, smul_zero, zero_mul, smul_zero]

/-- On the original six-dimensional representation the numerator is a nonzero scalar times
the rank-one reflection operator.
Source: Serre, §6; G34 Lemma 9.1 and Appendix A. -/
theorem printedPrimitiveCoefficient_on_printed :
    (∑ g, (printedPrimitiveCoefficient g : ℂ) • printedRepresentation g) =
      ((printedCharacterDenominator : ℂ) * (Fintype.card PrintedReflectionGroup : ℂ)) •
        printedRankOneOperator := by
  rw [printedPrimitiveCoefficient_action, printedPairedSelector_normalization]
  change (printedCharacterDenominator : ℂ) •
    (((Fintype.card PrintedReflectionGroup : ℂ) • (1 : Module.End ℂ (Fin 6 → ℂ))) *
      printedRankOneOperator) = _
  rw [smul_mul_assoc, one_mul, smul_smul]

/-- The fixed integral numerator has rank one on the printed complex representation.
Source: G34 Lemma 9.1; Serre, §6. -/
theorem printedPrimitiveCoefficient_rank :
    Module.finrank ℂ (LinearMap.range
      (∑ g, (printedPrimitiveCoefficient g : ℂ) • printedRepresentation g)) = 1 := by
  rw [printedPrimitiveCoefficient_on_printed,
    LinearMap.range_smul _ _ (mul_ne_zero
      (Nat.cast_ne_zero.mpr printedCharacterDenominator_ne_zero)
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))]
  exact printedRankOneOperator_rank

#print axioms printedCharacterDenominator_ne_zero
#print axioms printedCharacterNumerator_cast
#print axioms printedPrimitiveDenominator_ne_zero
#print axioms printedCharacterNumerator_action
#print axioms printedPrimitiveCoefficient_action
#print axioms printedPrimitiveCoefficient_kills_other
#print axioms printedPrimitiveCoefficient_on_printed
#print axioms printedPrimitiveCoefficient_rank
end HodgeLean.Foundations.Program.G34Native
