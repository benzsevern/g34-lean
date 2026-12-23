module

public import Mathlib

@[expose] public section

/-! # Integral convolution and its action on an arbitrary lattice -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

variable {G Λ : Type} [Group G] [Fintype G] [AddCommGroup Λ]

/-- Integral convolution of two coefficient functions on the same finite group.
Source: Serre, Linear Representations of Finite Groups, §6, the group algebra. -/
def integralConvolution (a b : G → ℤ) (g : G) : ℤ := ∑ h, a h * b (h⁻¹ * g)

/-- Evaluation of integral coefficients in a specified integral group action.
Source: Serre, §6, representations of the group algebra. -/
def integralAction (σ : G →* AddMonoid.End Λ) (a : G → ℤ) : AddMonoid.End Λ :=
  ∑ g, a g • σ g

/-- Integral convolution acts by composition on the original lattice.
Source: Serre, §6; the universal property of the integral group algebra. -/
theorem integralAction_convolution (σ : G →* AddMonoid.End Λ) (a b : G → ℤ) :
    integralAction σ (integralConvolution a b) = integralAction σ a * integralAction σ b := by
  classical
  unfold integralAction
  rw [Finset.sum_mul]
  simp only [integralConvolution, Finset.sum_smul, Finset.mul_sum, smul_mul_smul_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun g ↦ ?_
  change (a h * b (h⁻¹ * g)) • σ g =
    (a h * b (h⁻¹ * g)) • (σ h * σ (h⁻¹ * g))
  rw [← map_mul, mul_inv_cancel_left]

/-- A coefficient convolution identity gives the normalized projector equation on every
integral action, without selecting a complex decomposition of the lattice.
Source: Serre, §6, rational idempotents. -/
theorem integralAction_square (σ : G →* AddMonoid.End Λ) (a : G → ℤ) (N : ℕ)
    (ha : ∀ g, integralConvolution a a g = N • a g) :
    integralAction σ a * integralAction σ a = N • integralAction σ a := by
  rw [← integralAction_convolution]
  simp only [integralAction, ha, nsmul_eq_mul, zsmul_eq_mul, Finset.mul_sum,
    Int.cast_mul, Int.cast_natCast, mul_assoc]

#print axioms integralAction_convolution
#print axioms integralAction_square
end HodgeLean.Foundations.Program.G34Native
