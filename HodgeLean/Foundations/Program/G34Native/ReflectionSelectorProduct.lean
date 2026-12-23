module

public import HodgeLean.Foundations.Program.G34Native.CentralCharacterAction

@[expose] public section

/-! # A rank-one reflection factor after the character selector -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Right translation of coefficients multiplies their action by an involution.
Source: Serre, Linear Representations of Finite Groups, §6, multiplication in the group algebra. -/
theorem reflection_selector_product {G V : Type} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ G V)
    (c : G → ℂ) (s : G) (hs : s * s = 1) :
    (∑ g, (c g - c (g * s)) • τ g) = (∑ g, c g • τ g) * (1 - τ s) := by
  classical
  rw [mul_sub, mul_one]
  simp only [sub_smul, Finset.sum_sub_distrib, Finset.sum_mul, smul_mul_assoc]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight s) _ _ fun g ↦ ?_
  change c (g * s) • τ g = c (g * s) • (τ (g * s) * τ s)
  rw [← map_mul, mul_assoc, hs, mul_one]

#print axioms reflection_selector_product
end HodgeLean.Foundations.Program.G34Native
