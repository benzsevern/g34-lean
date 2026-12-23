module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.HomogeneousHilbertPolynomialProofs

/-! # Degree of the graded Hilbert polynomial

Implication from the Krull dimension of a homogeneous quotient and eventual
agreement with its graded Hilbert function to the degree of the polynomial.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace HodgeLean.Foundations.Library.Hilbert

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The degree of an eventual graded Hilbert polynomial is one less than the
Krull dimension in positive dimension. In dimension zero the polynomial vanishes.
Source: Bruns and Herzog, Cohen–Macaulay Rings, Theorem 4.1.3. -/
theorem homogeneousQuotient_hilbertPolynomial_degree
    {K : Type*} [Field K] {σ : Type*} [Finite σ]
    (I : HomogeneousIdeal (homogeneousSubmodule σ K)) (d : ℕ)
    (hd : ringKrullDim (MvPolynomial σ K ⧸ I.toIdeal) = (d : ℕ))
    (P : Polynomial ℚ)
    (hP : ∃ b : ℕ, ∀ t > b,
      (Module.finrank K ((homogeneousSubmodule σ K t) ⧸
        (I.toIdeal.restrictScalars K).comap (homogeneousSubmodule σ K t).subtype) : ℚ) =
          P.eval (t : ℚ)) :
    P.degree = if d = 0 then ⊥ else ((d - 1 : ℕ) : WithBot ℕ) :=
  homogeneousQuotient_hilbertPolynomial_degree_aux I d hd P hP

example
    {K : Type*} [Field K] {σ : Type*} [Finite σ]
    (I : HomogeneousIdeal (homogeneousSubmodule σ K)) (d : ℕ)
    (hd : ringKrullDim (MvPolynomial σ K ⧸ I.toIdeal) = (d : ℕ))
    (P : Polynomial ℚ)
    (hP : ∃ b : ℕ, ∀ t > b,
      (Module.finrank K ((homogeneousSubmodule σ K t) ⧸
        (I.toIdeal.restrictScalars K).comap (homogeneousSubmodule σ K t).subtype) : ℚ) =
          P.eval (t : ℚ)) :
    P.degree = if d = 0 then ⊥ else ((d - 1 : ℕ) : WithBot ℕ) :=
  homogeneousQuotient_hilbertPolynomial_degree I d hd P hP

end HodgeLean.Foundations.Library.Hilbert
