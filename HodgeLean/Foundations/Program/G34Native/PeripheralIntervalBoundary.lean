module

public import HodgeLean.Foundations.Program.G34Native.PeripheralIntervalActions

@[expose] public section

/-! # Boundary preservation for signed interval actions -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Conjugating every factor conjugates their product by the same element. -/
theorem peripheral_list_conjugate_prod {A : Type} [Group A] (c : A) (l : List A) :
    (l.map (fun x => c * x * c⁻¹)).prod = c * l.prod * c⁻¹ := by
  induction l with
  | nil => simp only [List.map_nil, List.prod_nil]; group
  | cons a l ih =>
      simp only [List.map_cons, List.prod_cons, ih]
      group

/-- A signed interval action fixes the interval's boundary word. -/
theorem PeripheralIntervalAction.boundary {A : Type} [Group A] {r : ℕ}
    {δ : Fin r → A} (s : PeripheralIntervalAction δ) :
    s.hom (peripheralIntervalProduct δ s.left s.right) =
      peripheralIntervalProduct δ s.left s.right := by
  let l := ((List.finRange r).filter (fun j => s.left ≤ j ∧ j ≤ s.right)).reverse
  let c := if s.negative then (peripheralIntervalProduct δ s.left s.right)⁻¹
    else peripheralIntervalProduct δ s.left s.right
  have h : ∀ j ∈ l, s.hom (δ j) = c * δ j * c⁻¹ := by
    intro j hj
    have hj' : s.left ≤ j ∧ j ≤ s.right := by
      have := (List.mem_filter.mp (List.mem_reverse.mp hj)).2
      exact of_decide_eq_true this
    exact (s.on_generator j).trans (ite_eq_left hj')
  change s.hom ((l.map δ).prod) = (l.map δ).prod
  rw [map_list_prod, List.map_map]
  have hm : l.map (fun j => s.hom (δ j)) = l.map (fun j => c * δ j * c⁻¹) :=
    List.map_congr_left h
  change (l.map (fun j => s.hom (δ j))).prod = _
  rw [hm]
  have hc := peripheral_list_conjugate_prod c (l.map δ)
  simp only [List.map_map, Function.comp_def] at hc
  rw [hc]
  change c * peripheralIntervalProduct δ s.left s.right * c⁻¹ =
    peripheralIntervalProduct δ s.left s.right
  dsimp only [c]
  split <;> group

end HodgeLean.Foundations.Program.G34Native
