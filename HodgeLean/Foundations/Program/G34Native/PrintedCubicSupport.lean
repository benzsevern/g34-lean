module

public import HodgeLean.Foundations.Program.G34Native.PrintedPrimitiveProjector
public import HodgeLean.Foundations.Program.G34Native.IntegralCubicSupport

@[expose] public section

/-! # Nontrivial cubic support of the printed primitive period numerator -/
set_option maxHeartbeats 400000
noncomputable section
open HodgeLean.Papers
namespace HodgeLean.Foundations.Program.G34Native

/-- The inverse retained scalar acts by the square of the printed cube root.
Source: G34 Appendix A; `printedQuadraticScalar_inv_matrix`. -/
theorem printedRepresentation_inverse_scalar :
    printedRepresentation printedQuadraticScalar⁻¹ = skelg34_omega ^ 2 • LinearMap.id := by
  apply LinearMap.ext
  intro v
  change (printedMatrix printedQuadraticScalar⁻¹).mulVec v = skelg34_omega ^ 2 • v
  rw [printedQuadraticScalar_inv_matrix, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- Translation of an inverse character by a scalar group element.
Source: Serre, §6; cyclic invariance and linearity of trace. -/
theorem inverseCharacter_scalar_translation {G V : Type} [Group G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (z g : G) (c : ℂ)
    (hz : ρ z⁻¹ = c • LinearMap.id) :
    LinearMap.trace ℂ V (ρ (z * g)⁻¹) = c * LinearMap.trace ℂ V (ρ g⁻¹) := by
  rw [mul_inv_rev, map_mul, hz, mul_smul_comm]
  change LinearMap.trace ℂ V (c • (ρ g⁻¹ * 1)) = _
  rw [mul_one, map_smul, smul_eq_mul]

/-- The paired integral central numerator has no trivial cubic constituent.
Source: Serre, §6; G34 Lemma 3.3 and the two nontrivial scalar characters. -/
theorem printedCentralCoefficient_cubic (g : PrintedReflectionGroup) :
    printedCentralCoefficient g + printedCentralCoefficient (printedQuadraticScalar * g) +
      printedCentralCoefficient (printedQuadraticScalar ^ 2 * g) = 0 := by
  have hi : (printedQuadraticScalar ^ 2)⁻¹ = printedQuadraticScalar :=
    inv_eq_of_mul_eq_one_left (by rw [← pow_succ', printedQuadraticScalar_cube])
  have hz2 : printedRepresentation (printedQuadraticScalar ^ 2)⁻¹ =
      skelg34_omega • LinearMap.id :=
    (congrArg printedRepresentation hi).trans printedRepresentation_scalar
  apply Int.cast_injective (α := ℂ)
  simp only [Int.cast_add, Int.cast_zero, printedCentralCoefficient_cast,
    inverseCharacter_scalar_translation printedRepresentation printedQuadraticScalar g
      (skelg34_omega ^ 2) printedRepresentation_inverse_scalar,
    inverseCharacter_scalar_translation printedRepresentation (printedQuadraticScalar ^ 2) g
      skelg34_omega hz2]
  let t := LinearMap.trace ℂ (Fin 6 → ℂ) (printedRepresentation g⁻¹)
  have ht : t + skelg34_omega ^ 2 * t + skelg34_omega * t = 0 := by
    linear_combination t * g34h_omega_sq_add
  have hb := congrArg (fun c : ℂ ↦ star c) ht
  simp only [star_add, star_mul, star_zero] at hb
  simp only [star_mul]
  linear_combination (6 * (printedCharacterDenominator : ℂ)) * ht +
    (6 * (printedCharacterDenominator : ℂ)) * hb

/-- The integral central action is annihilated by the cubic invariant selector.
Source: Serre, §6; `printedCentralCoefficient_cubic`. -/
theorem printedCentralCoefficient_cubic_action {Λ : Type} [AddCommGroup Λ]
    (σ : PrintedReflectionGroup →* AddMonoid.End Λ) :
    (1 + σ printedQuadraticScalar + (σ printedQuadraticScalar) ^ 2) *
      integralAction σ printedCentralCoefficient = 0 := by
  have hi : printedQuadraticScalar⁻¹ = printedQuadraticScalar ^ 2 :=
    inv_eq_of_mul_eq_one_left (by rw [← pow_succ, printedQuadraticScalar_cube])
  have hi2 : (printedQuadraticScalar ^ 2)⁻¹ = printedQuadraticScalar :=
    inv_eq_of_mul_eq_one_left (by rw [← pow_succ', printedQuadraticScalar_cube])
  apply integralAction_cubic_support
  intro g
  rw [hi, hi2]
  have he := printedCentralCoefficient_cubic g
  omega

/-- The primitive reflection factor retains the same nontrivial cubic support.
Source: Serre, §6; G34 Lemma 3.3. -/
theorem printedPrimitiveCoefficient_cubic_action {Λ : Type} [AddCommGroup Λ]
    (σ : PrintedReflectionGroup →* AddMonoid.End Λ) :
    (1 + σ printedQuadraticScalar + (σ printedQuadraticScalar) ^ 2) *
      integralAction σ printedPrimitiveCoefficient = 0 := by
  have hs : printedGenerator 0 * printedGenerator 0 = 1 := by
    rw [← pow_two, printedGenerator_sq]
  rw [printedPrimitiveCoefficient_difference,
    integralAction_reflection_difference σ printedCentralCoefficient (printedGenerator 0) hs,
    ← mul_assoc, printedCentralCoefficient_cubic_action σ, zero_mul]

#print axioms printedRepresentation_inverse_scalar
#print axioms inverseCharacter_scalar_translation
#print axioms printedCentralCoefficient_cubic
#print axioms printedCentralCoefficient_cubic_action
#print axioms printedPrimitiveCoefficient_cubic_action
end HodgeLean.Foundations.Program.G34Native
