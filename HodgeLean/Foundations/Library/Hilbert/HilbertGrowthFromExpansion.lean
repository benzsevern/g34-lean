module

public import HodgeLean.Foundations.Library.Hilbert.HilbertGrowthFromExpansionProofs

/-! # Fixed-polynomial kernel growth from bounded expansions

Implication from a supplied expansion bound and uniform postulation to the
kernel realization criterion over ℂ.
-/

@[expose] public section

open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Hilbert

local macro "HPoly" n:term:arg I:term:arg P:term:arg : term =>
  `(∃ d₀ : ℕ, ∀ d ≥ d₀, (quotientHilbertFunction $n $I d : ℚ) = Polynomial.eval (d : ℚ) $P)

/-- Bounded Gotzmann expansions give the growth input of the fixed-polynomial equation locus.
Source: `degreeKernel_realized_of_gotzmann_growth` and the definition of `nextDegreeProducts`. -/
theorem growth_of_bounded_gotzmann_expansions
    (minimumDegree : ℕ → Polynomial ℚ → ℕ)
    (hExpansion : ∀ (n : ℕ) (P : Polynomial ℚ),
      (∃ I : SaturatedIdeal n, HPoly n I.ideal P) →
      ∃ (r : ℕ) (a : Fin r → ℕ), Antitone a ∧
        max 1 r ≤ minimumDegree n P ∧
        ∀ d ≥ minimumDegree n P, (gotzmannExpansionValue a d : ℚ) = P.eval (d : ℚ)) :
    ∀ (n D k s : ℕ) (P : Polynomial ℚ),
      (∃ I : SaturatedIdeal n, HPoly n I.ideal P) → minimumDegree n P ≤ D →
      (k : ℚ) = P.eval (D : ℚ) → (s : ℚ) = P.eval ((D + 1 : ℕ) : ℚ) →
      (∀ I : SaturatedIdeal n, HPoly n I.ideal P →
        ∀ d ≥ D, (quotientHilbertFunction n I.ideal d : ℚ) = P.eval (d : ℚ)) →
      ∀ K : Submodule ℂ (homogeneousSubmodule (Fin (n + 1)) ℂ D),
        Module.finrank ℂ (_ ⧸ K) = k →
        s ≤ Module.finrank ℂ (_ ⧸ nextDegreeProducts n D K) →
        ∃ I : SaturatedIdeal n, HPoly n I.ideal P ∧ equationSpace n I.ideal D = K :=
  growth_of_bounded_gotzmann_expansions_aux minimumDegree hExpansion

example
    (minimumDegree : ℕ → Polynomial ℚ → ℕ)
    (hExpansion : ∀ (n : ℕ) (P : Polynomial ℚ),
      (∃ I : SaturatedIdeal n, HPoly n I.ideal P) →
      ∃ (r : ℕ) (a : Fin r → ℕ), Antitone a ∧
        max 1 r ≤ minimumDegree n P ∧
        ∀ d ≥ minimumDegree n P, (gotzmannExpansionValue a d : ℚ) = P.eval (d : ℚ)) :
    ∀ (n D k s : ℕ) (P : Polynomial ℚ),
      (∃ I : SaturatedIdeal n, HPoly n I.ideal P) → minimumDegree n P ≤ D →
      (k : ℚ) = P.eval (D : ℚ) → (s : ℚ) = P.eval ((D + 1 : ℕ) : ℚ) →
      (∀ I : SaturatedIdeal n, HPoly n I.ideal P →
        ∀ d ≥ D, (quotientHilbertFunction n I.ideal d : ℚ) = P.eval (d : ℚ)) →
      ∀ K : Submodule ℂ (homogeneousSubmodule (Fin (n + 1)) ℂ D),
        Module.finrank ℂ (_ ⧸ K) = k →
        s ≤ Module.finrank ℂ (_ ⧸ nextDegreeProducts n D K) →
        ∃ I : SaturatedIdeal n, HPoly n I.ideal P ∧ equationSpace n I.ideal D = K :=
  growth_of_bounded_gotzmann_expansions minimumDegree hExpansion

end HodgeLean.Foundations.Library.Hilbert
