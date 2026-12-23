module

public import HodgeLean.Foundations.Program.G34Native.PeripheralMinimalConjugators

@[expose] public section

/-! # From shortening a retained conjugator to shortening its conjugate -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- A shorter conjugator gives a strictly shorter image when the original
conjugator has no terminal occurrence of its middle generator.
Source: Artin, Theory of Braids, Annals of Mathematics 48 (1947), pp. 114–115. -/
theorem peripheral_conjugator_shortening {α : Type*} [DecidableEq α]
    (a : α) (c d : FreeGroup α)
    (hlast : ∀ b : Bool, c.toWord.getLast? ≠ some (a, b))
    (hshort : FreeGroup.norm (d * c) < FreeGroup.norm c) :
    FreeGroup.norm (d * (c * FreeGroup.of a * c⁻¹) * d⁻¹) <
      FreeGroup.norm (c * FreeGroup.of a * c⁻¹) := by
  have hold : FreeGroup.norm (c * FreeGroup.of a * c⁻¹) =
      2 * FreeGroup.norm c + 1 := by
    unfold FreeGroup.norm
    rw [peripheral_conjugate_reduced_word a c hlast]
    simp only [List.length_append, List.length_singleton, FreeGroup.invRev_length]
    omega
  have heq : d * (c * FreeGroup.of a * c⁻¹) * d⁻¹ =
      (d * c) * FreeGroup.of a * (d * c)⁻¹ := by group
  have h₁ := FreeGroup.norm_mul_le ((d * c) * FreeGroup.of a) (d * c)⁻¹
  have h₂ := FreeGroup.norm_mul_le (d * c) (FreeGroup.of a)
  rw [FreeGroup.norm_inv_eq] at h₁
  rw [FreeGroup.norm_of] at h₂
  rw [heq, hold]
  omega

end HodgeLean.Foundations.Program.G34Native
