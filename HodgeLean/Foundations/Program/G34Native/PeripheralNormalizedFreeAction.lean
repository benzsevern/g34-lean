module

public import HodgeLean.Foundations.Program.G34Native.PeripheralFreeBoundary

@[expose] public section

/-! # The normalized automorphism on the indexed free group -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The normalized sphere automorphism gives an indexed free-group automorphism
preserving the reversed boundary word literally.
Source: the free-group universal property, Mathlib `FreeGroup.lift`. -/
theorem peripheral_normalized_free_action {A : Type} [Group A] {n : ℕ}
    (δ : Fin (n + 1) → A) (hp : (List.ofFn δ).reverse.prod = 1)
    (hu : ∀ (H : Type) [Group H] (v : Fin (n + 1) → H),
      (List.ofFn v).reverse.prod = 1 →
      ∃! φ : A →* H, ∀ j, φ (δ j) = v j)
    (α : A ≃* A) (hc : ∀ j, IsConj (δ j) (α (δ j)))
    (hfix : α (δ (Fin.last n)) = δ (Fin.last n)) :
    ∃ (e : A ≃* FreeGroup (Fin n)) (β : FreeGroup (Fin n) ≃* FreeGroup (Fin n)),
      (∀ j, e (δ j.castSucc) = FreeGroup.of j) ∧
      (∀ j, IsConj (FreeGroup.of j) (β (FreeGroup.of j))) ∧
      β (List.ofFn (FreeGroup.of : Fin n → _)).reverse.prod =
        (List.ofFn (FreeGroup.of : Fin n → _)).reverse.prod ∧
      (∀ x, β (e x) = e (α x)) := by
  obtain ⟨e, he⟩ := peripheral_free_basis_equiv δ hp hu
  refine ⟨e, e.symm.trans (α.trans e), he, ?_, ?_, ?_⟩
  · exact peripheral_free_basis_conjugacy δ e he α hc
  · exact (peripheral_free_boundary_fixed_iff δ hp e he α).mp hfix
  · intro x
    change e (α (e.symm (e x))) = e (α x)
    rw [e.symm_apply_apply]

end HodgeLean.Foundations.Program.G34Native
