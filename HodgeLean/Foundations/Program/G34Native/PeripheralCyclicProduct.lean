module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.Logic.Equiv.Fin.Rotate

@[expose] public section

/-! # Reversed products of adjacent group differences -/

set_option maxHeartbeats 400000

namespace HodgeLean.Foundations.Program.G34Native

/-- Ordered adjacent differences telescope in the reversed multiplication convention. -/
theorem peripheral_reverse_chain_product {G : Type} [Group G] (n : ℕ)
    (f : Fin (n + 1) → G) :
    (List.ofFn (fun i : Fin n => (f i.succ)⁻¹ * f i.castSucc)).reverse.prod =
      (f (Fin.last n))⁻¹ * f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.reverse_concat, List.prod_cons]
    have ht : (List.ofFn (fun i : Fin n =>
        (f i.castSucc.succ)⁻¹ * f i.castSucc.castSucc)).reverse.prod =
        (f (Fin.last n).castSucc)⁻¹ * f (0 : Fin (n + 1)).castSucc :=
      ih (fun j => f j.castSucc)
    rw [ht]
    simp only [Fin.succ_last, Fin.castSucc_zero, mul_assoc, mul_inv_cancel_left]

/-- The product of all cyclic adjacent differences is the identity in reversed order. -/
theorem peripheral_reverse_cyclic_product {G : Type} [Group G] {r : ℕ}
    (hr : 0 < r) (f : Fin r → G) :
    (List.ofFn (fun i => (f (finRotate r i))⁻¹ * f i)).reverse.prod = 1 := by
  cases r with
  | zero => omega
  | succ n =>
    rw [List.ofFn_succ', List.concat_eq_append, List.reverse_concat, List.prod_cons]
    have hrot : ∀ i : Fin n, finRotate (n + 1) i.castSucc = i.succ := by
      intro i
      apply Fin.ext
      rw [coe_finRotate_of_ne_last (by intro h; have := congrArg Fin.val h; simp at this; omega)]
      rfl
    have ht : (List.ofFn (fun i : Fin n =>
        (f (finRotate (n + 1) i.castSucc))⁻¹ * f i.castSucc)).reverse.prod =
        (f (Fin.last n))⁻¹ * f 0 := by
      simpa only [hrot] using peripheral_reverse_chain_product n f
    rw [ht, finRotate_last]
    simp only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel]

#print axioms peripheral_reverse_cyclic_product
#print axioms peripheral_reverse_chain_product

end HodgeLean.Foundations.Program.G34Native
