module

public import HodgeLean.Foundations.Program.G34Native.PeripheralFreeBasis

@[expose] public section

/-! # Boundary transport through the indexed free basis -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The retained last puncture maps to the inverse reversed free boundary word. -/
theorem peripheral_free_basis_last {A : Type} [Group A] {n : ℕ}
    (δ : Fin (n + 1) → A) (hp : (List.ofFn δ).reverse.prod = 1)
    (e : A ≃* FreeGroup (Fin n))
    (he : ∀ j, e (δ j.castSucc) = FreeGroup.of j) :
    e (δ (Fin.last n)) = (List.ofFn (FreeGroup.of : Fin n → _)).reverse.prod⁻¹ := by
  rw [peripheral_last_eq δ hp, map_inv, map_list_prod, List.map_reverse,
    List.map_ofFn]
  simp only [Function.comp_def, he]

/-- Fixing the last puncture is exactly fixing the reversed free boundary word. -/
theorem peripheral_free_boundary_fixed_iff {A : Type} [Group A] {n : ℕ}
    (δ : Fin (n + 1) → A) (hp : (List.ofFn δ).reverse.prod = 1)
    (e : A ≃* FreeGroup (Fin n))
    (he : ∀ j, e (δ j.castSucc) = FreeGroup.of j) (β : A ≃* A) :
    β (δ (Fin.last n)) = δ (Fin.last n) ↔
      (e.symm.trans (β.trans e)) (List.ofFn (FreeGroup.of : Fin n → _)).reverse.prod =
        (List.ofFn (FreeGroup.of : Fin n → _)).reverse.prod := by
  have hlast := peripheral_free_basis_last δ hp e he
  have hpre : e.symm (List.ofFn (FreeGroup.of : Fin n → _)).reverse.prod =
      (δ (Fin.last n))⁻¹ := by
    apply e.injective
    rw [e.apply_symm_apply, map_inv, hlast, inv_inv]
  change _ ↔ e (β (e.symm _)) = _
  rw [hpre, map_inv, map_inv]
  constructor
  · intro h
    rw [h, hlast, inv_inv]
  · intro h
    apply e.injective
    apply inv_injective
    simpa only [hlast, inv_inv] using h

/-- Conjugating an automorphism into the free basis retains every peripheral index. -/
theorem peripheral_free_basis_conjugacy {A : Type} [Group A] {n : ℕ}
    (δ : Fin (n + 1) → A) (e : A ≃* FreeGroup (Fin n))
    (he : ∀ j, e (δ j.castSucc) = FreeGroup.of j)
    (β : A ≃* A) (hc : ∀ j, IsConj (δ j) (β (δ j))) (j : Fin n) :
    IsConj (FreeGroup.of j) ((e.symm.trans (β.trans e)) (FreeGroup.of j)) := by
  obtain ⟨a, ha⟩ := isConj_iff.mp (hc j.castSucc)
  apply isConj_iff.mpr
  refine ⟨e a, ?_⟩
  have hpre : e.symm (FreeGroup.of j) = δ j.castSucc := by
    rw [← he j, e.symm_apply_apply]
  change _ = e (β (e.symm (FreeGroup.of j)))
  rw [hpre, ← ha, map_mul, map_mul, map_inv, he]

end HodgeLean.Foundations.Program.G34Native
