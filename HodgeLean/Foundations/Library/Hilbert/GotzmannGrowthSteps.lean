module

public import HodgeLean.Foundations.Library.Hilbert.GotzmannGrowthStepsProofs

/-! # Macaulay growth and the successor step of Gotzmann persistence

These are implications from an admissible expansion for the Hilbert function of a
homogeneous quotient over `ℂ`. Persistence additionally uses a bound on the generator
degrees and equality in Macaulay’s bound. -/

@[expose] public section

noncomputable section
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Hilbert

/-- Macaulay’s upper bound for the next degree, written using an admissible Gotzmann expansion.
Source: M. Green, Restrictions of linear series to hyperplanes, and some results of Macaulay
and Gotzmann, LNM 1389 (1989), 76–86 (Macaulay growth). -/
theorem quotientHilbertFunction_le_succ_of_gotzmann_expansion (n d s : ℕ)
    (a : Fin s → ℕ) (ha : Antitone a) (hs : s ≤ d) (hd : 0 < d)
    (J : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hhom : J.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ))
    (hstart : quotientHilbertFunction n J d = gotzmannExpansionValue a d) :
    quotientHilbertFunction n J (d + 1) ≤ gotzmannExpansionValue a (d + 1) :=
  quotientHilbertFunction_le_succ_of_gotzmann_expansion_aux n d s a ha hs hd J hhom hstart

example (n d s : ℕ)
    (a : Fin s → ℕ) (ha : Antitone a) (hs : s ≤ d) (hd : 0 < d)
    (J : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hhom : J.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ))
    (hstart : quotientHilbertFunction n J d = gotzmannExpansionValue a d) :
    quotientHilbertFunction n J (d + 1) ≤ gotzmannExpansionValue a (d + 1) :=
  quotientHilbertFunction_le_succ_of_gotzmann_expansion n d s a ha hs hd J hhom hstart

/-- Gotzmann’s persistence step from degrees `d` and `d + 1` to degree `d + 2`.
Source: G. Gotzmann, Eine Bedingung für die Flachheit und das Hilbertpolynom eines
graduierten Ringes, Math. Z. 158 (1978), 61–70. -/
theorem quotientHilbertFunction_succ_succ_of_maximal_growth (n d s : ℕ)
    (a : Fin s → ℕ) (ha : Antitone a) (hs : s ≤ d) (hd : 0 < d)
    (J : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hhom : J.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ))
    (hgen : J = Ideal.span {f | f ∈ J ∧ ∃ e ≤ d, f.IsHomogeneous e})
    (hstart : quotientHilbertFunction n J d = gotzmannExpansionValue a d)
    (hnext : quotientHilbertFunction n J (d + 1) = gotzmannExpansionValue a (d + 1)) :
    quotientHilbertFunction n J (d + 2) = gotzmannExpansionValue a (d + 2) :=
  quotientHilbertFunction_succ_succ_of_maximal_growth_aux n d s a ha hs hd J hhom hgen hstart hnext

example (n d s : ℕ)
    (a : Fin s → ℕ) (ha : Antitone a) (hs : s ≤ d) (hd : 0 < d)
    (J : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hhom : J.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ))
    (hgen : J = Ideal.span {f | f ∈ J ∧ ∃ e ≤ d, f.IsHomogeneous e})
    (hstart : quotientHilbertFunction n J d = gotzmannExpansionValue a d)
    (hnext : quotientHilbertFunction n J (d + 1) = gotzmannExpansionValue a (d + 1)) :
    quotientHilbertFunction n J (d + 2) = gotzmannExpansionValue a (d + 2) :=
  quotientHilbertFunction_succ_succ_of_maximal_growth n d s a ha hs hd J hhom hgen hstart hnext

end HodgeLean.Foundations.Library.Hilbert
