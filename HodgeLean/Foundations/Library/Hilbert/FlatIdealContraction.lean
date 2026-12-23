module

public import HodgeLean.Foundations.Library.Hilbert.FlatContraction
public import Mathlib.Algebra.MvPolynomial.Equiv

@[expose] public section

/-! # Flat schematic contraction in polynomial coordinates -/
noncomputable section
namespace HodgeLean.Foundations.Library.Hilbert

/-- The schematic contraction of a generic polynomial ideal has flat quotient
as a module over the Dedekind base. This is independent of homogeneity.
Source: contraction_quotient_flat; Nitsure, Construction of Hilbert and Quot
Schemes, §5, valuative-criterion proof of Theorem 5.2 (schematic closure). -/
theorem polynomial_contraction_quotient_flat
    {R K σ : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [FaithfulSMul R K]
    (J : Ideal (MvPolynomial σ K)) :
    Module.Flat R ((MvPolynomial σ R) ⧸
      (Ideal.comap (MvPolynomial.map (algebraMap R K)) J).restrictScalars R) := by
  let f : MvPolynomial σ R →ₗ[R] MvPolynomial σ K :=
    (MvPolynomial.mapAlgHom (Algebra.ofId R K)).toLinearMap
  have h : (Ideal.comap (MvPolynomial.map (algebraMap R K)) J).restrictScalars R =
      ((J.restrictScalars K).restrictScalars R).comap f := by
    ext a
    rfl
  rw [h]
  exact contraction_quotient_flat f (J.restrictScalars K)

#print axioms polynomial_contraction_quotient_flat
end HodgeLean.Foundations.Library.Hilbert
