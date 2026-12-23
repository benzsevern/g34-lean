module

public import HodgeLean.Foundations.Library.Hilbert.HomogeneousHilbertSeriesProofs

/-! # Hilbert series of homogeneous coordinate rings

Implication from homogeneity to a polynomial numerator, from prime quotient
dimension to exact cancellation, and from a projective point closure to its
cone dimension. Fibre realization and transport are separate inputs.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry MvPolynomial

namespace HodgeLean.Foundations.Library.Hilbert

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The Hilbert series over the denominator given by the number of variables.
Source: Atiyah and Macdonald, Introduction to Commutative Algebra, Theorem 11.1. -/
theorem quotientHilbertFunction_exists_numerator
    (n : ℕ) (I : HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) ℂ)) :
    ∃ N : Polynomial ℚ, ∀ t : ℕ,
      (quotientHilbertFunction n I.toIdeal t : ℚ) =
        ((N : PowerSeries ℚ) * PowerSeries.invOneSubPow ℚ (n + 1)).coeff t :=
  quotientHilbertFunction_exists_numerator_aux n I

example
    (n : ℕ) (I : HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) ℂ)) :
    ∃ N : Polynomial ℚ, ∀ t : ℕ,
      (quotientHilbertFunction n I.toIdeal t : ℚ) =
        ((N : PowerSeries ℚ) * PowerSeries.invOneSubPow ℚ (n + 1)).coeff t :=
  quotientHilbertFunction_exists_numerator n I

/-- The exact cancellation at one for a homogeneous prime quotient.
Source: Atiyah and Macdonald, Introduction to Commutative Algebra, Chapter 11
(Theorems 11.1 and 11.14). -/
theorem quotientHilbertFunction_numerator_cancellation
    (n : ℕ) (I : HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) ℂ))
    (hprime : I.toIdeal.IsPrime) (d : ℕ)
    (hd : ringKrullDim (MvPolynomial (Fin (n + 1)) ℂ ⧸ I.toIdeal) = (d : ℕ))
    (N : Polynomial ℚ)
    (hN : ∀ t : ℕ, (quotientHilbertFunction n I.toIdeal t : ℚ) =
      ((N : PowerSeries ℚ) * PowerSeries.invOneSubPow ℚ (n + 1)).coeff t) :
    d + N.rootMultiplicity 1 = n + 1 ∧
      ∃ Q : Polynomial ℚ, Q.eval 1 ≠ 0 ∧
        N = Q * (1 - Polynomial.X) ^ N.rootMultiplicity 1 :=
  quotientHilbertFunction_numerator_cancellation_aux n I hprime d hd N hN

example
    (n : ℕ) (I : HomogeneousIdeal (homogeneousSubmodule (Fin (n + 1)) ℂ))
    (hprime : I.toIdeal.IsPrime) (d : ℕ)
    (hd : ringKrullDim (MvPolynomial (Fin (n + 1)) ℂ ⧸ I.toIdeal) = (d : ℕ))
    (N : Polynomial ℚ)
    (hN : ∀ t : ℕ, (quotientHilbertFunction n I.toIdeal t : ℚ) =
      ((N : PowerSeries ℚ) * PowerSeries.invOneSubPow ℚ (n + 1)).coeff t) :
    d + N.rootMultiplicity 1 = n + 1 ∧
      ∃ Q : Polynomial ℚ, Q.eval 1 ≠ 0 ∧
        N = Q * (1 - Polynomial.X) ^ N.rootMultiplicity 1 :=
  quotientHilbertFunction_numerator_cancellation n I hprime d hd N hN

/-- The affine cone over a projective point closure has one extra dimension.
Source: Stacks Project, Sections 27.8, 37.51, and 10.116 (charts, cone, and dimension). -/
theorem projectivePoint_ringKrullDim_quotient_eq
    {K : Type*} [Field K] {n : ℕ}
    (y : Proj (homogeneousSubmodule (Fin (n + 1)) K)) :
    ringKrullDim (MvPolynomial (Fin (n + 1)) K ⧸ y.asHomogeneousIdeal.toIdeal) =
      topologicalKrullDim (closure ({y} : Set (Proj (homogeneousSubmodule (Fin (n + 1)) K)))) + 1 :=
  projectivePoint_ringKrullDim_quotient_eq_aux y

example
    {K : Type*} [Field K] {n : ℕ}
    (y : Proj (homogeneousSubmodule (Fin (n + 1)) K)) :
    ringKrullDim (MvPolynomial (Fin (n + 1)) K ⧸ y.asHomogeneousIdeal.toIdeal) =
      topologicalKrullDim (closure ({y} : Set (Proj (homogeneousSubmodule (Fin (n + 1)) K)))) + 1 :=
  projectivePoint_ringKrullDim_quotient_eq y

end HodgeLean.Foundations.Library.Hilbert
