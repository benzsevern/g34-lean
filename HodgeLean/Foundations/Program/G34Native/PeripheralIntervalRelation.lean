module

public import HodgeLean.Foundations.Program.G34Native.PeripheralIntervalPartition
public import HodgeLean.Foundations.Program.G34Native.PeripheralIntervalBoundary

@[expose] public section

/-! # Preservation of the sphere relation under an interval action -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Conjugating a consecutive block by its own signed boundary preserves the relation. -/
theorem peripheral_interval_relation {A : Type} [Group A] {r : ℕ}
    (δ : Fin r → A) (a b : Fin r) (hab : a ≤ b) (negative : Bool)
    (hp : (List.ofFn δ).reverse.prod = 1) :
    let c := if negative then (peripheralIntervalProduct δ a b)⁻¹
      else peripheralIntervalProduct δ a b
    (List.ofFn (fun j => if a ≤ j ∧ j ≤ b then c * δ j * c⁻¹ else δ j)).reverse.prod = 1 := by
  let c := if negative then (peripheralIntervalProduct δ a b)⁻¹
    else peripheralIntervalProduct δ a b
  let v := fun j => if a ≤ j ∧ j ≤ b then c * δ j * c⁻¹ else δ j
  let lower := (List.finRange r).filter (fun j => decide (j < a))
  let middle := (List.finRange r).filter (fun j => decide (a ≤ j ∧ j ≤ b))
  let upper := (List.finRange r).filter (fun j => decide (b < j))
  have hl : lower.map v = lower.map δ := by
    apply List.map_congr_left
    intro j hj
    have hj' : j < a := of_decide_eq_true (List.mem_filter.mp hj).2
    exact ite_eq_right (fun h => (not_le_of_gt hj') h.1)
  have hu : upper.map v = upper.map δ := by
    apply List.map_congr_left
    intro j hj
    have hj' : b < j := of_decide_eq_true (List.mem_filter.mp hj).2
    exact ite_eq_right (fun h => (not_le_of_gt hj') h.2)
  have hm : middle.map v = (middle.map δ).map (fun x => c * x * c⁻¹) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro j hj
    have hj' : a ≤ j ∧ j ≤ b := of_decide_eq_true (List.mem_filter.mp hj).2
    exact ite_eq_left hj'
  have hboundary : (middle.map v).reverse.prod = (middle.map δ).reverse.prod := by
    rw [hm, ← List.map_reverse, peripheral_list_conjugate_prod, ← List.map_reverse]
    change c * peripheralIntervalProduct δ a b * c⁻¹ = peripheralIntervalProduct δ a b
    dsimp only [c]
    split <;> group
  have hpart : lower ++ middle ++ upper = List.finRange r :=
    peripheral_interval_partition a b hab
  have hfull : (List.ofFn v).reverse.prod = (List.ofFn δ).reverse.prod := by
    have hv : List.ofFn v = (List.finRange r).map v := by
      simp only [List.finRange, List.map_ofFn, Function.comp_def]
    have hd : List.ofFn δ = (List.finRange r).map δ := by
      simp only [List.finRange, List.map_ofFn, Function.comp_def]
    rw [hv, hd, ← hpart]
    simp only [List.map_append, List.reverse_append, List.prod_append,
      hl, hu, hboundary]
  exact hfull.trans hp

end HodgeLean.Foundations.Program.G34Native
