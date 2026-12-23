module

public import HodgeLean.Foundations.Program.G34Native.PeripheralPresentationEquiv

@[expose] public section

/-! # Eliminating the final generator in the reversed-product convention -/

set_option maxHeartbeats 400000
namespace HodgeLean.Foundations.Program.G34Native

/-- The final entry is determined by the finite entries, retaining their reversed order. -/
theorem peripheral_last_of_reverse_product {G : Type} [Group G] {n : ℕ}
    (a : Fin (n + 1) → G) (ha : (List.ofFn a).reverse.prod = 1) :
    a (Fin.last n) = ((List.ofFn (fun i : Fin n => a i.castSucc)).reverse.prod)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  simpa only [List.ofFn_succ', List.concat_eq_append, List.reverse_append,
    List.reverse_singleton, List.singleton_append, List.prod_cons] using ha

/-- A free finite tuple and its final reversed-product entry give the full presentation. -/
theorem peripheral_presentation_of_free_init {A : Type} [Group A] {n : ℕ}
    (a : Fin (n + 1) → A) (ha : (List.ofFn a).reverse.prod = 1)
    (hu : ∀ (H : Type) [Group H] (v : Fin n → H),
      ∃! φ : A →* H, ∀ i, φ (a i.castSucc) = v i) :
    ∀ (H : Type) [Group H] (v : Fin (n + 1) → H),
      (List.ofFn v).reverse.prod = 1 →
      ∃! φ : A →* H, ∀ i, φ (a i) = v i := by
  intro H _ v hv
  obtain ⟨φ, hφ, huniq⟩ := hu H (fun i => v i.castSucc)
  refine ⟨φ, ?_, fun ψ hψ => huniq ψ (fun i => hψ i.castSucc)⟩
  intro i
  refine Fin.lastCases ?_ (fun j => hφ j) i
  rw [peripheral_last_of_reverse_product a ha, map_inv, map_list_prod,
    List.map_reverse, List.map_ofFn]
  simpa only [Function.comp_def, hφ] using (peripheral_last_of_reverse_product v hv).symm

#print axioms peripheral_last_of_reverse_product
#print axioms peripheral_presentation_of_free_init
end HodgeLean.Foundations.Program.G34Native
