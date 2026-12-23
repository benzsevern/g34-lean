module

public import HodgeLean.Foundations.Library.Hilbert.GotzmannGenericInitialProofs

@[expose] public section

/-! # Generic initial ideals for homogeneous ideals

The specialization statement gives an implication from nonvanishing of a
polynomial in the coordinate matrix to inclusion of the generic generators.
The Hilbert function and strong stability statements use complex coefficients.
-/

noncomputable section
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeLean.Foundations.Library.Hilbert.GotzmannGenericInitial

open HodgeLean.Foundations.Library.Hilbert.GotzmannInitialIdeal (initialIdeal)
open HodgeLean.Foundations.Program (s2v_i2a_matrixSubstitution)

variable {n : ℕ}

/-- Finite generic initial generators survive on a principal open set.
Source: Caviglia and Sbarra, Zero-generic initial ideals, §1 (generic coordinates). -/
theorem initialIdeal_specialize_generators (m : MonomialOrder (Fin (n + 1)))
    (K : Type*) [Field K] [Algebra (MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℂ) K]
    [IsFractionRing (MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℂ) K]
    (J : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (S : Finset (Fin (n + 1) →₀ ℕ))
    (hS : monomialSpan K S = initialIdeal m (genericMatrixTransform n K J)) :
    ∃ P : MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℂ, P ≠ 0 ∧
      ∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
        A.det ≠ 0 → eval (fun ij => A ij.1 ij.2) P ≠ 0 →
          monomialSpan ℂ S ≤
            initialIdeal m (J.map (s2v_i2a_matrixSubstitution ℂ (n + 1) A).toRingHom) :=
  initialIdeal_specialize_generators_aux m K J S hS

example (m : MonomialOrder (Fin (n + 1)))
    (K : Type*) [Field K] [Algebra (MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℂ) K]
    [IsFractionRing (MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℂ) K]
    (J : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (S : Finset (Fin (n + 1) →₀ ℕ))
    (hS : monomialSpan K S = initialIdeal m (genericMatrixTransform n K J)) :
    ∃ P : MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℂ, P ≠ 0 ∧
      ∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
        A.det ≠ 0 → eval (fun ij => A ij.1 ij.2) P ≠ 0 →
          monomialSpan ℂ S ≤
            initialIdeal m (J.map (s2v_i2a_matrixSubstitution ℂ (n + 1) A).toRingHom) :=
  initialIdeal_specialize_generators m K J S hS

/-- Generic initial generators give the source Hilbert function over the ground field.
Source: Caviglia and Sbarra, Zero-generic initial ideals, §1 (initial ideals and Hilbert functions). -/
theorem genericGenerators_quotientHilbertFunction (m : MonomialOrder (Fin (n + 1)))
    (K : Type*) [Field K] [Algebra (MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℂ) K]
    [IsFractionRing (MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℂ) K]
    (J : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hJ : J.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ))
    (S : Finset (Fin (n + 1) →₀ ℕ))
    (hS : monomialSpan K S = initialIdeal m (genericMatrixTransform n K J)) (e : ℕ) :
    quotientHilbertFunction n (monomialSpan ℂ S) e = quotientHilbertFunction n J e :=
  genericGenerators_quotientHilbertFunction_aux m K J hJ S hS e

example (m : MonomialOrder (Fin (n + 1)))
    (K : Type*) [Field K] [Algebra (MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℂ) K]
    [IsFractionRing (MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℂ) K]
    (J : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hJ : J.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ))
    (S : Finset (Fin (n + 1) →₀ ℕ))
    (hS : monomialSpan K S = initialIdeal m (genericMatrixTransform n K J)) (e : ℕ) :
    quotientHilbertFunction n (monomialSpan ℂ S) e = quotientHilbertFunction n J e :=
  genericGenerators_quotientHilbertFunction m K J hJ S hS e

/-- A generic initial ideal over the complex numbers is strongly stable.
Source: Caviglia and Sbarra, Zero-generic initial ideals, §1 (Borel fixedness and strong stability). -/
theorem genericInitial_stronglyStable (m : MonomialOrder (Fin (n + 1)))
    (horder : ∀ i j : Fin (n + 1), i < j →
      m.toSyn (Finsupp.single j 1) < m.toSyn (Finsupp.single i 1))
    (J M : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hJ : J.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ))
    (P : MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℂ)
    (hP : P ≠ 0)
    (hgeneric : ∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      A.det ≠ 0 → eval (fun ij => A ij.1 ij.2) P ≠ 0 →
        initialIdeal m (J.map (s2v_i2a_matrixSubstitution ℂ (n + 1) A).toRingHom) = M)
    (a : Fin (n + 1) →₀ ℕ) (ha : monomial a (1 : ℂ) ∈ M)
    (i j : Fin (n + 1)) (hij : i < j) (hj : 0 < a j) :
    monomial (a - Finsupp.single j 1 + Finsupp.single i 1) (1 : ℂ) ∈ M :=
  genericInitial_stronglyStable_aux m horder J M hJ P hP hgeneric a ha i j hij hj

example (m : MonomialOrder (Fin (n + 1)))
    (horder : ∀ i j : Fin (n + 1), i < j →
      m.toSyn (Finsupp.single j 1) < m.toSyn (Finsupp.single i 1))
    (J M : Ideal (MvPolynomial (Fin (n + 1)) ℂ))
    (hJ : J.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ))
    (P : MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℂ)
    (hP : P ≠ 0)
    (hgeneric : ∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      A.det ≠ 0 → eval (fun ij => A ij.1 ij.2) P ≠ 0 →
        initialIdeal m (J.map (s2v_i2a_matrixSubstitution ℂ (n + 1) A).toRingHom) = M)
    (a : Fin (n + 1) →₀ ℕ) (ha : monomial a (1 : ℂ) ∈ M)
    (i j : Fin (n + 1)) (hij : i < j) (hj : 0 < a j) :
    monomial (a - Finsupp.single j 1 + Finsupp.single i 1) (1 : ℂ) ∈ M :=
  genericInitial_stronglyStable m horder J M hJ P hP hgeneric a ha i j hij hj

end HodgeLean.Foundations.Library.Hilbert.GotzmannGenericInitial
