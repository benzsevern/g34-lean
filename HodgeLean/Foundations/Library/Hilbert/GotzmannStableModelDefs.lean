module

public import HodgeLean.Foundations.Library.Hilbert.MacaulayUpperShadowDefs

@[expose] public section

open MvPolynomial

namespace HodgeLean.Foundations.Library.Hilbert

/-- The degree slice of unit monomials outside an ideal.
Source: Eisenbud, Commutative Algebra with a View Toward Algebraic Geometry (1995), §15.3. -/
noncomputable def standardMonomialSlice {σ K : Type*} [Fintype σ] [Field K]
    (J : Ideal (MvPolynomial σ K)) (q : ℕ) : Finset (σ →₀ ℕ) := by
  classical
  exact (monomialDegreeSlice σ q).filter fun m => monomial m (1 : K) ∉ J

example {σ K : Type*} [Fintype σ] [Field K] (q : ℕ) :
    standardMonomialSlice (⊤ : Ideal (MvPolynomial σ K)) q = ∅ := by
  classical
  simp [standardMonomialSlice]

end HodgeLean.Foundations.Library.Hilbert
