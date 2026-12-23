module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFieldTransferChecks

import HodgeLean.Foundations.Library.Hilbert.ComplexProjDegreeBound

@[expose] public section

open AlgebraicGeometry MvPolynomial

namespace HodgeLean.Foundations.Library.Hilbert

attribute [local instance] MvPolynomial.gradedAlgebra

theorem projectiveField_uniform_degree_bound_aux (n : ℕ) (P : Polynomial ℚ) :
    ∃ D : ℕ, ∀ (K : Type) [Field K] [CharZero K]
      (J : (Proj (homogeneousSubmodule (Fin (n + 1)) K)).IdealSheafData),
      ProjectiveFieldTransferChecks.EventualRank K J P →
        ∀ d ≥ D, ProjectiveFieldTransferChecks.DegreeBoundAt K J P d := by
  exact ProjectiveFieldTransferChecks.uniformDegreeBound_of_native_regularity n P
    (complexProj_degreeBoundAt_of_native_regularity P)

#print axioms projectiveField_uniform_degree_bound_aux

end HodgeLean.Foundations.Library.Hilbert
