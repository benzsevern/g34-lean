module

public import HodgeLean.Foundations.Program.G34Native.IntegralGroupRingAction

@[expose] public section

/-! # Multiplication by a reflection in an integral group action -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native
variable {G Λ : Type} [Group G] [Fintype G] [AddCommGroup Λ]

/-- A right-translated coefficient function evaluates to multiplication by the involution.
Source: Serre, Linear Representations of Finite Groups, §6. -/
theorem integralAction_right_involution (σ : G →* AddMonoid.End Λ)
    (a : G → ℤ) (s : G) (hs : s * s = 1) :
    (∑ g, a (g * s) • σ g) = integralAction σ a * σ s := by
  classical
  simp only [integralAction, Finset.sum_mul, smul_mul_assoc]
  refine Fintype.sum_equiv (Equiv.mulRight s) _ _ fun g ↦ ?_
  change a (g * s) • σ g = a (g * s) • (σ (g * s) * σ s)
  rw [← map_mul, mul_assoc, hs, mul_one]

/-- A left-translated coefficient function evaluates to left multiplication by the involution.
Source: Serre, §6. -/
theorem integralAction_left_involution (σ : G →* AddMonoid.End Λ)
    (a : G → ℤ) (s : G) (hs : s * s = 1) :
    (∑ g, a (s * g) • σ g) = σ s * integralAction σ a := by
  classical
  simp only [integralAction, Finset.mul_sum, mul_smul_comm]
  refine Fintype.sum_equiv (Equiv.mulLeft s) _ _ fun g ↦ ?_
  change a (s * g) • σ g = a (s * g) • (σ s * σ (s * g))
  rw [← map_mul, ← mul_assoc, hs, one_mul]

/-- Cyclic coefficient symmetry suffices for commutation with a specified involution.
Source: Serre, §6, central class functions. -/
theorem integralAction_commutes_involution (σ : G →* AddMonoid.End Λ)
    (a : G → ℤ) (s : G) (hs : s * s = 1) (ha : ∀ g, a (g * s) = a (s * g)) :
    integralAction σ a * σ s = σ s * integralAction σ a := by
  rw [← integralAction_right_involution σ a s hs,
    ← integralAction_left_involution σ a s hs]
  exact Finset.sum_congr rfl fun g _ ↦ congrArg (fun n : ℤ ↦ n • σ g) (ha g)

/-- Subtracting the right translate is the integral reflection factor.
Source: Serre, §6. -/
theorem integralAction_reflection_difference (σ : G →* AddMonoid.End Λ)
    (a : G → ℤ) (s : G) (hs : s * s = 1) :
    integralAction σ (fun g ↦ a g - a (g * s)) = integralAction σ a * (1 - σ s) := by
  simp only [integralAction, sub_smul, Finset.sum_sub_distrib]
  rw [mul_sub, mul_one]
  exact congrArg (fun f : AddMonoid.End Λ ↦ (∑ g, a g • σ g) - f)
    (integralAction_right_involution σ a s hs)

#print axioms integralAction_right_involution
#print axioms integralAction_left_involution
#print axioms integralAction_commutes_involution
#print axioms integralAction_reflection_difference
end HodgeLean.Foundations.Program.G34Native
