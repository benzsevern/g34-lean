module

public import HodgeLean.Foundations.Library.Hilbert.GotzmannCrystallizationProofs

@[expose] public section

/-! # Crystallization at a homogeneous degree bound

The monomial model gives an implication from equality with its truncation in
degree `d + 1` to generation in degrees at most `d`.
The truncation and quotient comparisons use the standard polynomial grading.
These statements give no Hodge-conjecture or abelian-variety milestone.
-/

noncomputable section
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Hilbert

/-- A homogeneous ideal generated in degrees at most `d` has a Hilbert-function-preserving
monomial model whose generation bound follows from equality with its truncation in degree `d + 1`.
Source: M. Green, Generic Initial Ideals, Six Lectures on Commutative Algebra (1998),
Corollary 2.28 (crystallization principle). -/
theorem exists_monomial_model_with_crystallization (n d : ℕ)
    (J : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hhom : J.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ))
    (hgen : J = Ideal.span {f | f ∈ J ∧ ∃ e ≤ d, f.IsHomogeneous e}) :
    ∃ M : Ideal (MvPolynomial (Fin (n + 1)) ℂ),
      M.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ) ∧
      M = Ideal.span {f | f ∈ M ∧ ∃ m : Fin (n + 1) →₀ ℕ, f = monomial m 1} ∧
      (∀ e, quotientHilbertFunction n M e = quotientHilbertFunction n J e) ∧
      (quotientHilbertFunction n (Ideal.span {f | f ∈ M ∧ ∃ e ≤ d, f.IsHomogeneous e})
          (d + 1) = quotientHilbertFunction n M (d + 1) →
        M = Ideal.span {f | f ∈ M ∧ ∃ e ≤ d, f.IsHomogeneous e}) :=
  exists_monomial_model_with_crystallization_aux n d J hhom hgen

example (n d : ℕ)
    (J : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hhom : J.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ))
    (hgen : J = Ideal.span {f | f ∈ J ∧ ∃ e ≤ d, f.IsHomogeneous e}) :
    ∃ M : Ideal (MvPolynomial (Fin (n + 1)) ℂ),
      M.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ) ∧
      M = Ideal.span {f | f ∈ M ∧ ∃ m : Fin (n + 1) →₀ ℕ, f = monomial m 1} ∧
      (∀ e, quotientHilbertFunction n M e = quotientHilbertFunction n J e) ∧
      (quotientHilbertFunction n (Ideal.span {f | f ∈ M ∧ ∃ e ≤ d, f.IsHomogeneous e})
          (d + 1) = quotientHilbertFunction n M (d + 1) →
        M = Ideal.span {f | f ∈ M ∧ ∃ e ≤ d, f.IsHomogeneous e}) :=
  exists_monomial_model_with_crystallization n d J hhom hgen

/-- The span of the homogeneous elements through degree `d` is homogeneous
and retains the degree-`d` equation space.
Source: Mathlib, Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal (homogeneous spans). -/
theorem homogeneous_span_le_degree_data (n d : ℕ)
    (J : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) :
    let T : Ideal (MvPolynomial (Fin (n + 1)) ℂ) :=
      Ideal.span {f | f ∈ J ∧ ∃ e ≤ d, f.IsHomogeneous e}
    T.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ) ∧
      equationSpace n T d = equationSpace n J d :=
  homogeneous_span_le_degree_data_aux n d J

example (n d : ℕ)
    (J : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) :
    let T : Ideal (MvPolynomial (Fin (n + 1)) ℂ) :=
      Ideal.span {f | f ∈ J ∧ ∃ e ≤ d, f.IsHomogeneous e}
    T.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ) ∧
      equationSpace n T d = equationSpace n J d :=
  homogeneous_span_le_degree_data n d J

/-- Ideal inclusion gives a surjection on each degree quotient.
Source: Mathlib, Submodule.mapQ and LinearMap.finrank_le_finrank_of_surjective. -/
theorem quotientHilbertFunction_antitone (n d : ℕ)
    (I J : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (hle : I ≤ J) :
    quotientHilbertFunction n J d ≤ quotientHilbertFunction n I d :=
  quotientHilbertFunction_antitone_aux n d I J hle

example (n d : ℕ)
    (I J : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (hle : I ≤ J) :
    quotientHilbertFunction n J d ≤ quotientHilbertFunction n I d :=
  quotientHilbertFunction_antitone n d I J hle

end HodgeLean.Foundations.Library.Hilbert
