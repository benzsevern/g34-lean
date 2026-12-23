module

public import HodgeLean.Foundations.Program.G34Native.PrintedCentralConvolution
public import HodgeLean.Foundations.Program.G34Native.IntegralReflectionFactor
public import HodgeLean.Foundations.Program.G34Native.PrintedQuadraticSupport

@[expose] public section

/-! # The integral primitive projector equation on the retained cover periods -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The integral central coefficients have cyclic symmetry at every pair of elements.
Source: Serre, Linear Representations of Finite Groups, §6; cyclic invariance of trace. -/
theorem printedCentralCoefficient_cyclic (g h : PrintedReflectionGroup) :
    printedCentralCoefficient (g * h) = printedCentralCoefficient (h * g) := by
  apply Int.cast_injective (α := ℂ)
  rw [printedCentralCoefficient_cast, printedCentralCoefficient_cast]
  simp only [mul_inv_rev, map_mul, LinearMap.trace_mul_comm]

/-- The primitive coefficients are the integral reflection difference of the central ones.
Source: Serre, §6; the definitions retaining the same denominator and first reflection. -/
theorem printedPrimitiveCoefficient_difference :
    printedPrimitiveCoefficient = fun g ↦
      printedCentralCoefficient g - printedCentralCoefficient (g * printedGenerator 0) := by
  funext g
  dsimp [printedPrimitiveCoefficient, printedCentralCoefficient]
  ring

/-- The fixed primitive numerator is a normalized integral projector in every group action.
Source: Serre, §6; the paired central idempotent and `(1 - s₀)² = 2(1 - s₀)`. -/
theorem printedPrimitiveCoefficient_square {Λ : Type} [AddCommGroup Λ]
    (σ : PrintedReflectionGroup →* AddMonoid.End Λ) :
    integralAction σ printedPrimitiveCoefficient * integralAction σ printedPrimitiveCoefficient =
      printedPrimitiveDenominator • integralAction σ printedPrimitiveCoefficient := by
  have hs : printedGenerator 0 * printedGenerator 0 = 1 := by
    rw [← pow_two, printedGenerator_sq]
  have hS : σ (printedGenerator 0) * σ (printedGenerator 0) = 1 :=
    (map_mul σ _ _).symm.trans ((congrArg σ hs).trans (map_one σ))
  have hc := integralAction_commutes_involution σ printedCentralCoefficient
    (printedGenerator 0) hs (fun g ↦ printedCentralCoefficient_cyclic g (printedGenerator 0))
  have he := printedCentralCoefficient_square σ
  have hp : integralAction σ printedPrimitiveCoefficient =
      integralAction σ printedCentralCoefficient * (1 - σ (printedGenerator 0)) := by
    rw [printedPrimitiveCoefficient_difference]
    exact integralAction_reflection_difference σ printedCentralCoefficient (printedGenerator 0) hs
  have hh := centralSelector_reflection_square (integralAction σ printedCentralCoefficient)
    (σ (printedGenerator 0))
    (printedCharacterDenominator * Fintype.card PrintedReflectionGroup) he hS hc
  rw [← hp] at hh
  simpa only [printedPrimitiveDenominator, Nat.mul_assoc] using hh

/-- The projector equation holds on the actual periods of each retained sphere cover.
Source: Serre, §6; Birkenhake–Lange, Complex Abelian Varieties, §§5.3, 12.1. -/
theorem printedPrimitiveCoefficient_period_square {r : ℕ}
    (D : GaloisCurveCover PrintedReflectionGroup r) (x : b3_periodLattice ℂ D.C) :
    b4_groupEnd ℂ printedPrimitiveCoefficient (b4_groupEnd ℂ printedPrimitiveCoefficient x) =
      printedPrimitiveDenominator • b4_groupEnd ℂ printedPrimitiveCoefficient x := by
  have he := congrArg (fun f : AddMonoid.End (b3_periodLattice ℂ D.C) ↦ f x)
    (printedPrimitiveCoefficient_square (curvePeriodAction D))
  convert he using 1 <;> rfl

#print axioms printedCentralCoefficient_cyclic
#print axioms printedPrimitiveCoefficient_difference
#print axioms printedPrimitiveCoefficient_square
#print axioms printedPrimitiveCoefficient_period_square
end HodgeLean.Foundations.Program.G34Native
