module

public import Mathlib.Data.Nat.Basic
public import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # The numerical descent in Mumford's regularity bound

These numerical lemmas isolate the termination argument. They assert no geometric
cohomology estimate; such estimates must be established for the actual Čech complexes.
-/

namespace HodgeLean.Foundations.Library.Hilbert

/-- Checked: a nonincreasing natural sequence that strictly decreases whenever
nonzero vanishes by its initial value, and remains zero thereafter.
Source: Nitsure, Construction of Hilbert and Quot Schemes, proof of Theorem 2.3,
the bound on the number of strict decreases of h¹. -/
theorem vanishing_bound_of_strict_descent (f : ℕ → ℕ)
    (hmono : ∀ k, f (k + 1) ≤ f k)
    (hdrop : ∀ k, f k ≠ 0 → f (k + 1) < f k) :
    ∀ k ≥ f 0, f k = 0 := by
  have hbound : ∀ k, f k ≤ f 0 - k := by
    intro k
    induction k with
    | zero => exact le_refl _
    | succ k ih =>
      have hm := hmono k
      by_cases hk : f k = 0
      · omega
      · have hd := hdrop k hk
        omega
  intro k hk
  have hb := hbound k
  omega

/-- Checked: if a plateau in a nonincreasing sequence propagates one step, and
the sequence eventually vanishes, then every nonzero value must strictly decrease.
Source: Nitsure, proof of Theorem 2.3, following Remark 2.2. -/
theorem strict_descent_of_propagating_plateaus (f : ℕ → ℕ)
    (hmono : ∀ k, f (k + 1) ≤ f k)
    (hplateau : ∀ k, f (k + 1) = f k → f (k + 1 + 1) = f (k + 1))
    (hvanish : ∃ N, ∀ k ≥ N, f k = 0) :
    ∀ k, f k ≠ 0 → f (k + 1) < f k := by
  intro k hk
  have hm := hmono k
  have hne : f (k + 1) ≠ f k := by
    intro heq
    have hp : ∀ l, f (k + l + 1) = f (k + l) := by
      intro l
      induction l with
      | zero => exact heq
      | succ l ih =>
        simpa only [Nat.add_assoc] using hplateau (k + l) ih
    have hc : ∀ l, f (k + l) = f k := by
      intro l
      induction l with
      | zero => rfl
      | succ l ih => exact (hp l).trans ih
    obtain ⟨N, hN⟩ := hvanish
    exact hk ((hc N).symm.trans (hN (k + N) (Nat.le_add_left N k)))
  omega

/-- Checked: the explicit numerical bound in Mumford's argument follows from
monotonicity, plateau propagation, and eventual vanishing.
Source: Nitsure, proof of Theorem 2.3. -/
theorem mumford_descent_bound (f : ℕ → ℕ)
    (hmono : ∀ k, f (k + 1) ≤ f k)
    (hplateau : ∀ k, f (k + 1) = f k → f (k + 1 + 1) = f (k + 1))
    (hvanish : ∃ N, ∀ k ≥ N, f k = 0) :
    ∀ k ≥ f 0, f k = 0 :=
  vanishing_bound_of_strict_descent f hmono
    (strict_descent_of_propagating_plateaus f hmono hplateau hvanish)

#print axioms vanishing_bound_of_strict_descent
#print axioms strict_descent_of_propagating_plateaus
#print axioms mumford_descent_bound

end HodgeLean.Foundations.Library.Hilbert
