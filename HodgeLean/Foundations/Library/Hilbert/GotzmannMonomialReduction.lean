module

public import HodgeLean.Foundations.Library.Hilbert.GotzmannMonomialReductionProofs

/-! # Monomial reduction for the lower inequality in Gotzmann persistence

The two steps give the lower inequality from a Hilbert-function-preserving
monomial model and the growth of its monomial multiples.
This numerical statement gives no Hodge-conjecture or abelian-variety milestone.
-/

@[expose] public section

noncomputable section
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Hilbert

/-- A generic initial ideal at maximal growth has a monomial generating set in the same degree bound.
Source: M. Green, Generic Initial Ideals, Six Lectures on Commutative Algebra (1998),
Corollary 2.28 (crystallization principle). -/
theorem exists_monomial_model_of_gotzmann_growth (n d s : ℕ)
    (a : Fin s → ℕ) (ha : Antitone a) (hs : s ≤ d) (hd : 0 < d)
    (J : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hhom : J.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ))
    (hgen : J = Ideal.span {f | f ∈ J ∧ ∃ e ≤ d, f.IsHomogeneous e})
    (hstart : quotientHilbertFunction n J d = gotzmannExpansionValue a d)
    (hnext : quotientHilbertFunction n J (d + 1) = gotzmannExpansionValue a (d + 1)) :
    ∃ M : Ideal (MvPolynomial (Fin (n + 1)) ℂ),
      M.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ) ∧
      M = Ideal.span {f | f ∈ M ∧ ∃ e ≤ d, f.IsHomogeneous e} ∧
      M = Ideal.span {f | f ∈ M ∧ ∃ m : Fin (n + 1) →₀ ℕ, f = monomial m 1} ∧
      ∀ e, quotientHilbertFunction n M e = quotientHilbertFunction n J e :=
  exists_monomial_model_of_gotzmann_growth_aux n d s a ha hs hd J hhom hgen hstart hnext

example (n d s : ℕ)
    (a : Fin s → ℕ) (ha : Antitone a) (hs : s ≤ d) (hd : 0 < d)
    (J : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hhom : J.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ))
    (hgen : J = Ideal.span {f | f ∈ J ∧ ∃ e ≤ d, f.IsHomogeneous e})
    (hstart : quotientHilbertFunction n J d = gotzmannExpansionValue a d)
    (hnext : quotientHilbertFunction n J (d + 1) = gotzmannExpansionValue a (d + 1)) :
    ∃ M : Ideal (MvPolynomial (Fin (n + 1)) ℂ),
      M.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ) ∧
      M = Ideal.span {f | f ∈ M ∧ ∃ e ≤ d, f.IsHomogeneous e} ∧
      M = Ideal.span {f | f ∈ M ∧ ∃ m : Fin (n + 1) →₀ ℕ, f = monomial m 1} ∧
      ∀ e, quotientHilbertFunction n M e = quotientHilbertFunction n J e :=
  exists_monomial_model_of_gotzmann_growth n d s a ha hs hd J hhom hgen hstart hnext

/-- The monomial case of the lower inequality in the successor step.
Source: S. Murai, A combinatorial proof of Gotzmann's persistence theorem for monomial
ideals, arXiv:math/0504429. -/
theorem gotzmann_monomial_growth_lower_bound (n d s : ℕ)
    (a : Fin s → ℕ) (ha : Antitone a) (hs : s ≤ d) (hd : 0 < d)
    (J : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hhom : J.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ))
    (hgen : J = Ideal.span {f | f ∈ J ∧ ∃ e ≤ d, f.IsHomogeneous e})
    (hmon : J = Ideal.span {f | f ∈ J ∧ ∃ m : Fin (n + 1) →₀ ℕ, f = monomial m 1})
    (hstart : quotientHilbertFunction n J d = gotzmannExpansionValue a d)
    (hnext : quotientHilbertFunction n J (d + 1) = gotzmannExpansionValue a (d + 1)) :
    gotzmannExpansionValue a (d + 2) ≤ quotientHilbertFunction n J (d + 2) :=
  gotzmann_monomial_growth_lower_bound_aux n d s a ha hs hd J hhom hgen hmon hstart hnext

example (n d s : ℕ)
    (a : Fin s → ℕ) (ha : Antitone a) (hs : s ≤ d) (hd : 0 < d)
    (J : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hhom : J.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ))
    (hgen : J = Ideal.span {f | f ∈ J ∧ ∃ e ≤ d, f.IsHomogeneous e})
    (hmon : J = Ideal.span {f | f ∈ J ∧ ∃ m : Fin (n + 1) →₀ ℕ, f = monomial m 1})
    (hstart : quotientHilbertFunction n J d = gotzmannExpansionValue a d)
    (hnext : quotientHilbertFunction n J (d + 1) = gotzmannExpansionValue a (d + 1)) :
    gotzmannExpansionValue a (d + 2) ≤ quotientHilbertFunction n J (d + 2) :=
  gotzmann_monomial_growth_lower_bound n d s a ha hs hd J hhom hgen hmon hstart hnext

end HodgeLean.Foundations.Library.Hilbert
