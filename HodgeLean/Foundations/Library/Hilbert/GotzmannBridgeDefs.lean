module

public import HodgeLean.Foundations.Library.Hilbert.HilbertData
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

noncomputable section
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Hilbert

/-- The natural-degree value of a Gotzmann expansion of length `s`, indexed from zero.
The admissible range uses antitone `a` and degrees at least `s`.
Source: Gotzmann, Math. Z. 158 (1978), 61–70. -/
def gotzmannExpansionValue {s : ℕ} (a : Fin s → ℕ) (d : ℕ) : ℕ :=
  ∑ i : Fin s, (d + a i - i.val).choose (a i)

example (d : ℕ) (a : Fin 0 → ℕ) : gotzmannExpansionValue a d = 0 := by
  simp [gotzmannExpansionValue]

end HodgeLean.Foundations.Library.Hilbert
