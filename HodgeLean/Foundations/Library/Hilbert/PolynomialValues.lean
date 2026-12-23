module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Algebra.CharZero.Infinite

@[expose] public section

/-! # Uniqueness from eventual Hilbert values -/

noncomputable section

namespace HodgeLean.Foundations.Library.Hilbert

/-- Checked: eventual agreement on natural degrees determines a rational polynomial.
Source: uniqueness of the Hilbert polynomial; Nitsure, §2. -/
theorem polynomial_eq_of_eventual_nat_eval_eq (P Q : Polynomial ℚ) (d₀ : ℕ)
    (h : ∀ d ≥ d₀, P.eval (d : ℚ) = Q.eval (d : ℚ)) : P = Q := by
  apply Polynomial.eq_of_infinite_eval_eq
  have hinj : Function.Injective (fun d : ℕ => ((d + d₀ : ℕ) : ℚ)) := by
    intro a b hab
    exact Nat.add_right_cancel (Nat.cast_injective hab)
  apply (Set.infinite_range_of_injective hinj).mono
  rintro x ⟨d, rfl⟩
  exact h (d + d₀) (Nat.le_add_left d₀ d)

#print axioms polynomial_eq_of_eventual_nat_eval_eq

end HodgeLean.Foundations.Library.Hilbert
