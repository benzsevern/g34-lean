module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveUniformFieldBoundProofs

/-! # Uniform projective degree bounds over characteristic-zero fields

Implication from the eventual section-rank law to kernel generation, positive
Čech vanishing and the prescribed quotient rank at every sufficiently large degree.
-/

@[expose] public section

open AlgebraicGeometry MvPolynomial

namespace HodgeLean.Foundations.Library.Hilbert

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Choose a single degree for the fixed Hilbert polynomial before choosing the field
and the closed subscheme.
Source: Nitsure, Construction of Hilbert and Quot Schemes, arXiv:math/0504590 v1, §2, Theorem 2.3, and §5, Use of m-Regularity (checked against source). -/
theorem projectiveField_uniform_degree_bound (n : ℕ) (P : Polynomial ℚ) :
    ∃ D : ℕ, ∀ (K : Type) [Field K] [CharZero K]
      (J : (Proj (homogeneousSubmodule (Fin (n + 1)) K)).IdealSheafData),
      ProjectiveFieldTransferChecks.EventualRank K J P →
        ∀ d ≥ D, ProjectiveFieldTransferChecks.DegreeBoundAt K J P d :=
  projectiveField_uniform_degree_bound_aux n P

#print axioms projectiveField_uniform_degree_bound

end HodgeLean.Foundations.Library.Hilbert
