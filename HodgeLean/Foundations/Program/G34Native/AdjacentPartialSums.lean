module

public import Mathlib.Algebra.BigOperators.Fin
public import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Partial sums with two adjacent summands replaced -/
open scoped BigOperators
namespace HodgeLean.Foundations.Program.G34Native
variable {V : Type*} [AddCommGroup V] {r : ℕ}

lemma adjacent_sum_succ (f : Fin r → V) (i : Fin r) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < i.val + 1), f j) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < i.val), f j) + f i := by
  have h : Finset.univ.filter (fun j : Fin r => j.val < i.val + 1) =
      insert i (Finset.univ.filter (fun j : Fin r => j.val < i.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]
    omega
  rw [h, Finset.sum_insert (by simp), add_comm]

/-- Replacing two adjacent summands with the same sum changes only the intermediate prefix.
Source: finite-sum additivity. -/
theorem adjacent_partial_sum (f e : Fin r → V) (a b : Fin r)
    (hab : b.val = a.val + 1) (hpair : e a + e b = f a + f b)
    (hother : ∀ i, i ≠ a → i ≠ b → e i = f i) (k : ℕ) (hk : k ≤ r) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < k), e j) =
      if k = b.val then
        (∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < a.val), f j) + e a
      else ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < k), f j := by
  induction k with
  | zero => simp [show (0 : ℕ) ≠ b.val by omega]
  | succ k ih =>
    have hkr : k < r := by omega
    rw [adjacent_sum_succ e ⟨k, hkr⟩, ih (by omega)]
    by_cases ha : k = a.val
    · subst k
      rw [if_neg (by omega), if_pos (by omega)]
    · by_cases hb : k = b.val
      · subst k
        rw [if_pos rfl, if_neg (by omega), adjacent_sum_succ f ⟨b.val, hkr⟩]
        simp only [show (⟨b.val, hkr⟩ : Fin r) = b from Fin.ext rfl]
        have hfa := adjacent_sum_succ f a
        rw [← hab] at hfa
        rw [hfa, add_assoc, hpair, ← add_assoc]
      · rw [if_neg hb, if_neg (by omega), adjacent_sum_succ f ⟨k, hkr⟩,
          hother ⟨k, hkr⟩ (by intro h; exact ha (congrArg Fin.val h))
            (by intro h; exact hb (congrArg Fin.val h))]

#print axioms adjacent_partial_sum
end HodgeLean.Foundations.Program.G34Native
