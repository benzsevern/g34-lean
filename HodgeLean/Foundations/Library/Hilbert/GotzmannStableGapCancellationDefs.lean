module

public import HodgeLean.Foundations.Library.Hilbert.GotzmannInitialIdeal
public import HodgeLean.Foundations.Library.Hilbert.HilbertData

@[expose] public section

noncomputable section
open MvPolynomial

namespace HodgeLean.Foundations.Library.Hilbert.GotzmannStableGapCancellation

/-- Monomial multiples of the lifts whose designated leading exponents lie below c.
Source: Caviglia and Sbarra, Zero-generic initial ideals, proof of Theorem 2.7 (Buchberger criterion). -/
def liftProductsBelow (n : ℕ) (m : MonomialOrder (Fin (n + 1)))
    (S : Set (Fin (n + 1) →₀ ℕ))
    (g : S → MvPolynomial (Fin (n + 1)) ℂ) (c : Fin (n + 1) →₀ ℕ) :
    Submodule ℂ (MvPolynomial (Fin (n + 1)) ℂ) :=
  Submodule.span ℂ {p | ∃ (a : S) (e : Fin (n + 1) →₀ ℕ),
    m.toSyn (e + a.1) < m.toSyn c ∧ p = monomial e (1 : ℂ) * g a}

example (n : ℕ) (m : MonomialOrder (Fin (n + 1)))
    (S : Set (Fin (n + 1) →₀ ℕ))
    (g : S → MvPolynomial (Fin (n + 1)) ℂ) (c : Fin (n + 1) →₀ ℕ) :
    (0 : MvPolynomial (Fin (n + 1)) ℂ) ∈ liftProductsBelow n m S g c :=
  (liftProductsBelow n m S g c).zero_mem

end HodgeLean.Foundations.Library.Hilbert.GotzmannStableGapCancellation
