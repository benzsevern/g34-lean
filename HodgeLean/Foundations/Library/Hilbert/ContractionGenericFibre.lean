module

public import HodgeLean.Foundations.Library.Hilbert.FlatIdealContraction
public import Mathlib.RingTheory.MvPolynomial.Localization
public import Mathlib.RingTheory.Localization.Ideal

@[expose] public section

/-! # Recovery of the generic polynomial ideal after contraction -/
noncomputable section
namespace HodgeLean.Foundations.Library.Hilbert
attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- Extending the contracted polynomial ideal back to the localization recovers
the original ideal. The localization hypothesis is essential.
Source: MvPolynomial.isLocalization and IsLocalization.map_under;
Nitsure, Construction of Hilbert and Quot Schemes, §5, Theorem 5.2. -/
theorem polynomial_contraction_generic_fibre
    {R K σ : Type*} [CommRing R] [CommRing K] [Algebra R K]
    (S : Submonoid R) [IsLocalization S K]
    (J : Ideal (MvPolynomial σ K)) :
    Ideal.map (MvPolynomial.map (algebraMap R K))
      (Ideal.comap (MvPolynomial.map (algebraMap R K)) J) = J := by
  simpa only [Ideal.under, MvPolynomial.algebraMap_def] using
    (IsLocalization.map_under (S.map (MvPolynomial.C (σ := σ)))
      (MvPolynomial σ K) J)

#print axioms polynomial_contraction_generic_fibre
end HodgeLean.Foundations.Library.Hilbert
