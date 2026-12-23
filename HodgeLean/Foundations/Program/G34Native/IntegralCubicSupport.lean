module

public import HodgeLean.Foundations.Program.G34Native.IntegralGroupRingAction

@[expose] public section

/-! # Cubic support from an integral coefficient identity -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
variable {G Λ : Type} [Group G] [Fintype G] [AddCommGroup Λ]

/-- Left translation of the coefficients evaluates to left multiplication in every action.
Source: Serre, Linear Representations of Finite Groups, §6, integral group algebras. -/
theorem integralAction_left_translation (σ : G →* AddMonoid.End Λ) (a : G → ℤ) (s : G) :
    (∑ g, a (s⁻¹ * g) • σ g) = σ s * integralAction σ a := by
  classical
  simp only [integralAction, Finset.mul_sum, mul_smul_comm]
  refine Fintype.sum_equiv (Equiv.mulLeft s⁻¹) _ _ fun g ↦ ?_
  change a (s⁻¹ * g) • σ g = a (s⁻¹ * g) • (σ s * σ (s⁻¹ * g))
  rw [← map_mul, mul_inv_cancel_left]

/-- An integral coefficient support identity annihilates the cubic invariant part of the
numerator image in every integral representation.
Source: Serre, §6; the trivial-character selector of a cyclic group of order three. -/
theorem integralAction_cubic_support (σ : G →* AddMonoid.End Λ)
    (a : G → ℤ) (z : G)
    (ha : ∀ g, a g + a (z⁻¹ * g) + a ((z ^ 2)⁻¹ * g) = 0) :
    (1 + σ z + (σ z) ^ 2) * integralAction σ a = 0 := by
  rw [add_mul, add_mul, one_mul, ← map_pow σ z 2,
    ← integralAction_left_translation σ a z,
    ← integralAction_left_translation σ a (z ^ 2)]
  unfold integralAction
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp only [← add_smul, ha, zero_smul, Finset.sum_const_zero]

#print axioms integralAction_left_translation
#print axioms integralAction_cubic_support
end HodgeLean.Foundations.Program.G34Native
