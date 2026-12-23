module

public import HodgeLean.Foundations.Library.Hilbert.ContractionGenericFibre
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

/-! # Homogeneous components under coefficient change -/
noncomputable section
open MvPolynomial
namespace HodgeLean.Foundations.Library.Hilbert
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Coefficient change commutes with taking a fixed homogeneous component.
Source: MvPolynomial.coeff_homogeneousComponent and MvPolynomial.coeff_map. -/
theorem coefficient_map_homogeneousComponent
    {R S σ : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (p : MvPolynomial σ R) (d : ℕ) :
    homogeneousComponent d (map f p) = map f (homogeneousComponent d p) := by
  classical
  ext a
  simp only [coeff_homogeneousComponent, coeff_map]
  split_ifs <;> simp only [map_zero]

/-- Contracting a homogeneous polynomial ideal preserves homogeneity.
Source: coefficient_map_homogeneousComponent and
MvPolynomial.homogeneousComponent_mem_of_mem. -/
theorem polynomial_contraction_homogeneous
    {R S σ : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (J : Ideal (MvPolynomial σ S))
    (hJ : J.IsHomogeneous (homogeneousSubmodule σ S)) :
    (Ideal.comap (map f) J).IsHomogeneous (homogeneousSubmodule σ R) := by
  intro d p hp
  change map f (DirectSum.decompose (homogeneousSubmodule σ R) p d) ∈ J
  rw [← DirectSum.Decomposition.decompose'_eq, MvPolynomial.decomposition.decompose'_apply]
  rw [← coefficient_map_homogeneousComponent]
  exact homogeneousComponent_mem_of_mem hJ hp d

#print axioms coefficient_map_homogeneousComponent
#print axioms polynomial_contraction_homogeneous
end HodgeLean.Foundations.Library.Hilbert
