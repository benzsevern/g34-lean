module

public import Mathlib.Data.List.FinRange
public import HodgeLean.Foundations.Program.G34Native.PeripheralIntervalPartition

@[expose] public section

/-! # Determining a block boundary from the retained exterior factors -/
set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- A homomorphism fixing the exterior generators fixes the interval boundary
because the three ordered factors retain the sphere relation. -/
theorem peripheral_interval_boundary_fixed_of_exterior {A : Type} [Group A] {r : ℕ}
    (δ : Fin r → A) (hp : (List.ofFn δ).reverse.prod = 1)
    (f : A →* A) (a b : Fin r) (hab : a ≤ b)
    (hf : ∀ j, ¬(a ≤ j ∧ j ≤ b) → f (δ j) = δ j) :
    f (peripheralIntervalProduct δ a b) = peripheralIntervalProduct δ a b := by
  let l0 := (List.finRange r).filter (fun j => decide (j < a))
  let l1 := (List.finRange r).filter (fun j => decide (a ≤ j ∧ j ≤ b))
  let l2 := (List.finRange r).filter (fun j => decide (b < j))
  have hsplit : l0 ++ l1 ++ l2 = List.finRange r := peripheral_interval_partition a b hab
  have hfull : (l2.reverse.map δ).prod * (l1.reverse.map δ).prod * (l0.reverse.map δ).prod = 1 := by
    have h : ((List.finRange r).reverse.map δ).prod = 1 := by
      simpa only [List.ofFn_eq_map, List.map_reverse] using hp
    rw [← hsplit] at h
    simpa only [List.reverse_append, List.map_append, List.prod_append, mul_assoc] using h
  have hfix (l : List (Fin r)) (h : ∀ j ∈ l, f (δ j) = δ j) :
      f (l.map δ).prod = (l.map δ).prod := by
    rw [map_list_prod, List.map_map]
    congr 1
    apply List.map_congr_left
    exact h
  have h0 : f (l0.reverse.map δ).prod = (l0.reverse.map δ).prod := by
    apply hfix
    intro j hj
    have hja : j < a := of_decide_eq_true (List.mem_filter.mp (List.mem_reverse.mp hj)).2
    exact hf j (fun h => not_le.mpr hja h.1)
  have h2 : f (l2.reverse.map δ).prod = (l2.reverse.map δ).prod := by
    apply hfix
    intro j hj
    have hbj : b < j := of_decide_eq_true (List.mem_filter.mp (List.mem_reverse.mp hj)).2
    exact hf j (fun h => not_le.mpr hbj h.2)
  have h := congrArg f hfull
  simp only [map_mul, map_one, h0, h2] at h
  exact mul_left_cancel (mul_right_cancel (h.trans hfull.symm))

end HodgeLean.Foundations.Program.G34Native
