module

public import HodgeLean.Foundations.Program.G34Native.PeripheralIntervalBoundary

@[expose] public section

/-! # Retaining the action on every contained or pointwise fixed boundary word -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- A homomorphism fixing each retained factor fixes that exact interval boundary. -/
theorem peripheral_interval_product_fixed {A : Type} [Group A] {r : ℕ}
    (δ : Fin r → A) (f : A →* A) (a b : Fin r)
    (hf : ∀ j, a ≤ j ∧ j ≤ b → f (δ j) = δ j) :
    f (peripheralIntervalProduct δ a b) = peripheralIntervalProduct δ a b := by
  unfold peripheralIntervalProduct
  rw [map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j hj
  have h := (List.mem_filter.mp (List.mem_reverse.mp hj)).2
  exact hf j (of_decide_eq_true h)

/-- Every contained interval boundary is conjugated by the same signed boundary
as its retained generators. -/
theorem PeripheralIntervalAction.subproduct {A : Type} [Group A] {r : ℕ}
    {δ : Fin r → A} (s : PeripheralIntervalAction δ) (a b : Fin r)
    (ha : s.left ≤ a) (hb : b ≤ s.right) :
    s.hom (peripheralIntervalProduct δ a b) =
      (if s.negative then (peripheralIntervalProduct δ s.left s.right)⁻¹
        else peripheralIntervalProduct δ s.left s.right) * peripheralIntervalProduct δ a b *
      (if s.negative then (peripheralIntervalProduct δ s.left s.right)⁻¹
        else peripheralIntervalProduct δ s.left s.right)⁻¹ := by
  let l := ((List.finRange r).filter (fun j => a ≤ j ∧ j ≤ b)).reverse
  let c := if s.negative then (peripheralIntervalProduct δ s.left s.right)⁻¹
    else peripheralIntervalProduct δ s.left s.right
  have hmap : ∀ j ∈ l, s.hom (δ j) = c * δ j * c⁻¹ := by
    intro j hj
    have h := of_decide_eq_true (List.mem_filter.mp (List.mem_reverse.mp hj)).2
    exact (s.on_generator j).trans (ite_eq_left ⟨le_trans ha h.1, le_trans h.2 hb⟩)
  change s.hom ((l.map δ).prod) = c * (l.map δ).prod * c⁻¹
  rw [map_list_prod, List.map_map]
  have heq : l.map (fun j => s.hom (δ j)) = l.map (fun j => c * δ j * c⁻¹) :=
    List.map_congr_left hmap
  change (l.map (fun j => s.hom (δ j))).prod = c * (l.map δ).prod * c⁻¹
  rw [heq]
  simpa only [List.map_map, Function.comp_def] using peripheral_list_conjugate_prod c (l.map δ)

end HodgeLean.Foundations.Program.G34Native
