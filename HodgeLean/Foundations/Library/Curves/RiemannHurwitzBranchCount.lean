module

public import Mathlib

@[expose] public section

-- Preserve the qualified name used by the existing paper arithmetic checks.
namespace HodgeLean.Papers

/-- Riemann–Hurwitz for a Galois cover of `ℙ¹` of degree `n` with branch orders `e_j`:
`2g − 2 = n (−2 + Σ_j (1 − 1/e_j))`.
Source: G32 v0.16, proof of Lemma 3.6. -/
def riemannHurwitzEuler (n : ℕ) (orders : List ℕ) : ℚ :=
  n * (-2 + (orders.map fun e => 1 - 1 / (e : ℚ)).sum)

example : riemannHurwitzEuler 2 [2, 2] = -2 := by norm_num [riemannHurwitzEuler]

/-- For a degree-`d` Galois cover of the sphere, a branch order `e` contributes
`d - d / e` to total ramification. This is the integer form of the branch-data
genus formula `2g - 2`, using exact division for each branch order.
Source: Forster, *Lectures on Riemann Surfaces*, Theorem 17.14;
`riemannHurwitzEuler` (G32 v0.16, proof of Lemma 3.6). -/
theorem riemannHurwitzEuler_eq_int_branch_count (d : ℕ) (orders : List ℕ)
    (horders : ∀ e ∈ orders, e ≠ 0 ∧ e ∣ d) :
    riemannHurwitzEuler d orders =
      ((-2 * (d : ℤ) + (orders.map fun e => (d : ℤ) - ((d / e : ℕ) : ℤ)).sum : ℤ) : ℚ) := by
  induction orders with
  | nil => simp [riemannHurwitzEuler, mul_comm]
  | cons e es ih =>
    obtain ⟨hne, hdvd⟩ := horders e (List.mem_cons_self)
    have htail := ih (fun f hf => horders f (List.mem_cons_of_mem e hf))
    have hdiv : ((d / e : ℕ) : ℚ) = (d : ℚ) / (e : ℚ) :=
      Nat.cast_div hdvd (by exact_mod_cast hne)
    have heuler :
        riemannHurwitzEuler d (e :: es) =
          (d : ℚ) * (-2 + ((1 - 1 / (e : ℚ)) +
            (es.map fun f => 1 - 1 / (f : ℚ)).sum)) := rfl
    rw [heuler]
    simp only [riemannHurwitzEuler, Int.cast_add, Int.cast_mul, Int.cast_neg,
      Int.cast_ofNat, Int.cast_natCast, List.map_cons, List.sum_cons, Int.cast_sub] at htail ⊢
    rw [hdiv]
    have hmul : (d : ℚ) * (1 / (e : ℚ)) = (d : ℚ) / (e : ℚ) := by
      rw [mul_one_div]
    linear_combination htail - hmul

#print axioms riemannHurwitzEuler_eq_int_branch_count

end HodgeLean.Papers
