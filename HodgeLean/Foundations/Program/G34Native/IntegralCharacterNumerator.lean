module

public import HodgeLean.Foundations.Program.G34Native.PrintedRationalCharacter
public import HodgeLean.Foundations.Program.G34Native.PrintedReflectionFinite

@[expose] public section

/-! # One integral normalization for the rational reflection character pair -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- A finite rational family has a common nonzero natural denominator.
Source: localization of ℤ at its nonzero elements; Serre, Linear Representations of
Finite Groups, §6, rational group-ring idempotents. -/
theorem finite_rational_integral_multiple {ι : Type} [Finite ι] (f : ι → ℚ) :
    ∃ N : ℕ, N ≠ 0 ∧ ∃ a : ι → ℤ, ∀ i, (a i : ℚ) = (N : ℚ) * f i := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors ℤ) f
  choose a ha using hb
  have hn : (b : ℤ) ≠ 0 := nonZeroDivisors.ne_zero b.property
  refine ⟨(b : ℤ).natAbs, by simpa using hn, fun i ↦ (b : ℤ).sign * a i, ?_⟩
  intro i
  have hi : (a i : ℚ) = (b : ℤ) • f i := ha i
  rw [Int.cast_mul, hi, zsmul_eq_mul, ← mul_assoc, ← Int.cast_mul,
    Int.sign_mul_self_eq_natAbs, Int.cast_natCast]

/-- An integral numerator for the inverse character pair of the actual printed group.
The denominator is common to all elements and independent of any curve or cover index.
Source: Serre, §6; `printedCharacter_pair_rational` and finite denominator clearing. -/
theorem printedCharacter_integral_numerator :
    ∃ N : ℕ, N ≠ 0 ∧ ∃ a : PrintedReflectionGroup → ℤ, ∀ g,
      (a g : ℂ) = (N : ℂ) *
        (LinearMap.trace ℂ (Fin 6 → ℂ) (printedRepresentation g⁻¹) +
          star (LinearMap.trace ℂ (Fin 6 → ℂ) (printedRepresentation g⁻¹))) := by
  obtain ⟨N, hN, a, ha⟩ := finite_rational_integral_multiple
    (fun g : PrintedReflectionGroup ↦ printedRationalCharacter g⁻¹)
  refine ⟨N, hN, a, fun g ↦ ?_⟩
  have he := congrArg (fun q : ℚ ↦ (q : ℂ)) (ha g)
  simpa only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast,
    printedRationalCharacter_cast] using he

#print axioms finite_rational_integral_multiple
#print axioms printedCharacter_integral_numerator
end HodgeLean.Foundations.Program.G34Native
