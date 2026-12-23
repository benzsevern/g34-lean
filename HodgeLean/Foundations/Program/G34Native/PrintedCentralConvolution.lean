module

public import HodgeLean.Foundations.Program.G34Native.PairedCharacterConvolution
public import HodgeLean.Foundations.Program.G34Native.PrintedPrimitiveNumerator
public import HodgeLean.Foundations.Program.G34Native.IntegralGroupRingAction

@[expose] public section

/-! # Integral convolution for the paired central character numerator -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The degree-six multiple of the paired character numerator, before the reflection factor.
Source: Serre, Linear Representations of Finite Groups, §6, rational central idempotents. -/
def printedCentralCoefficient (g : PrintedReflectionGroup) : ℤ :=
  6 * printedCharacterNumerator g

/-- Evaluation of the integral central numerator retains the original paired character.
Source: Serre, §6; `printedCharacterNumerator_cast`. -/
theorem printedCentralCoefficient_cast (g : PrintedReflectionGroup) :
    (printedCentralCoefficient g : ℂ) = (6 : ℂ) * (printedCharacterDenominator : ℂ) *
      (LinearMap.trace ℂ (Fin 6 → ℂ) (printedRepresentation g⁻¹) +
        star (LinearMap.trace ℂ (Fin 6 → ℂ) (printedRepresentation g⁻¹))) := by
  simp only [printedCentralCoefficient, Int.cast_mul, Int.cast_ofNat,
    printedCharacterNumerator_cast, mul_assoc]

/-- The central numerator satisfies its integral convolution identity before acting on any
curve's periods.
Source: Serre, §§2.6, 6; Schur orthogonality for the paired reflection constituents. -/
theorem printedCentralCoefficient_convolution (g : PrintedReflectionGroup) :
    integralConvolution printedCentralCoefficient printedCentralCoefficient g =
      (printedCharacterDenominator * Fintype.card PrintedReflectionGroup) •
        printedCentralCoefficient g := by
  apply Int.cast_injective (α := ℂ)
  simp only [integralConvolution, Int.cast_sum, Int.cast_mul, nsmul_eq_mul,
    Int.cast_natCast, Nat.cast_mul, printedCentralCoefficient_cast]
  let χ (k : PrintedReflectionGroup) : ℂ :=
    LinearMap.trace ℂ (Fin 6 → ℂ) (printedRepresentation k⁻¹) +
      star (LinearMap.trace ℂ (Fin 6 → ℂ) (printedRepresentation k⁻¹))
  change (∑ k, (6 * (printedCharacterDenominator : ℂ) * χ k) *
      (6 * (printedCharacterDenominator : ℂ) * χ (k⁻¹ * g))) =
    ((printedCharacterDenominator : ℂ) * (Fintype.card PrintedReflectionGroup : ℂ)) *
      (6 * (printedCharacterDenominator : ℂ) * χ g)
  have hf : (∑ k, (6 * (printedCharacterDenominator : ℂ) * χ k) *
      (6 * (printedCharacterDenominator : ℂ) * χ (k⁻¹ * g))) =
      (36 * (printedCharacterDenominator : ℂ) ^ 2) * ∑ k, χ k * χ (k⁻¹ * g) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hf]
  have hp : (6 : ℂ) * (∑ k, χ k * χ (k⁻¹ * g)) =
      (Fintype.card PrintedReflectionGroup : ℂ) * χ g := printedCharacterPair_convolution g
  linear_combination (6 * (printedCharacterDenominator : ℂ) ^ 2) * hp

/-- The central convolution identity evaluates on every integral group action, including the
retained period action of every marked cover.
Source: Serre, §6, the integral group algebra. -/
theorem printedCentralCoefficient_square {Λ : Type} [AddCommGroup Λ]
    (σ : PrintedReflectionGroup →* AddMonoid.End Λ) :
    integralAction σ printedCentralCoefficient * integralAction σ printedCentralCoefficient =
      (printedCharacterDenominator * Fintype.card PrintedReflectionGroup) •
        integralAction σ printedCentralCoefficient :=
  integralAction_square σ printedCentralCoefficient _ printedCentralCoefficient_convolution

#print axioms printedCentralCoefficient_cast
#print axioms printedCentralCoefficient_convolution
#print axioms printedCentralCoefficient_square
end HodgeLean.Foundations.Program.G34Native
