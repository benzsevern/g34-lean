module

public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

/-! # Original support fibres under literal product equivalences -/
noncomputable section
namespace HodgeLean.Foundations.Motives

/-- Transporting the original support into a product retains the cardinality
of its exact fibre over the specified second coordinate. -/
theorem card_product_image_support_fibre
    {P A B : Type} (H : P ≃ A × B) (T : Set P) (y : B) :
    Nat.card {a : A | (a, y) ∈ H '' T} =
      Nat.card {z : P | z ∈ T ∧ (H z).2 = y} := by
  let φ : {z : P | z ∈ T ∧ (H z).2 = y} → {a : A | (a, y) ∈ H '' T} := fun z =>
    ⟨(H z.1).1, ⟨z.1, z.2.1, Prod.ext rfl z.2.2⟩⟩
  have hφ : Function.Bijective φ := by
    constructor
    · intro a b hab
      apply Subtype.ext
      apply H.injective
      exact Prod.ext (congrArg Subtype.val hab) (a.2.2.trans b.2.2.symm)
    · intro a
      obtain ⟨z, hz, hza⟩ := a.2
      exact ⟨⟨z, hz, congrArg Prod.snd hza⟩, Subtype.ext (congrArg Prod.fst hza)⟩
  exact Nat.card_congr (Equiv.ofBijective φ hφ).symm

end HodgeLean.Foundations.Motives
