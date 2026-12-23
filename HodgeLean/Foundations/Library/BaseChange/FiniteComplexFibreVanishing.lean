module

public import HodgeLean.Foundations.Library.BaseChange.ResidueInjectionProjectivity
public import HodgeLean.Foundations.Library.BaseChange.FibreH1Cokernel
public import HodgeLean.Foundations.Library.BaseChange.CokernelGeneralizedInverse
public import Mathlib.Algebra.Category.ModuleCat.Basic

@[expose] public section

/-! # Finite projective H⁰ of a complex with vanishing fibre H¹

Checked: H¹ is the kernel of the second differential modulo the range
of the first. No assertion that it is the first cokernel is used.
-/
noncomputable section
namespace HodgeLean.Foundations.Library.BaseChange
universe u v

/-- Only the first three projective terms are needed for projectivity of H⁰.
Source: Hartshorne, Algebraic Geometry, III.12.7–12.11, finite-complex algebra. -/
theorem finite_projective_kernel_of_fibre_H1_zero
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {P Q T : Type v} [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q] [AddCommGroup T] [Module R T]
    [Module.Finite R P] [Module.Projective R P]
    [Module.Finite R Q] [Module.Projective R Q]
    [Module.Finite R T] [Module.Projective R T]
    (d : P →ₗ[R] Q) (e : Q →ₗ[R] T) (hde : e.comp d = 0)
    (hH1 : ∀ p : PrimeSpectrum R,
      Subsingleton (LinearMap.ker (e.baseChange p.asIdeal.ResidueField) ⧸
        (LinearMap.range (d.baseChange p.asIdeal.ResidueField)).comap
          (LinearMap.ker (e.baseChange p.asIdeal.ResidueField)).subtype)) :
    Module.Finite R (LinearMap.ker d) ∧ Module.Projective R (LinearMap.ker d) := by
  letI := projective_of_residueField_injective (cokernelNextDifferential d e hde)
    (fun p => cokernelNextDifferential_baseChange_injective d e hde _ (hH1 p))
  obtain ⟨a, ha⟩ := exists_generalizedInverse_of_projective_cokernel d
  exact finite_projective_kernel_of_generalizedInverse d a ha

/-- The finite-complex H⁰ statement. Source: Hartshorne, Algebraic Geometry, III.12.7–12.11,
finite-complex algebra. -/
theorem finite_projective_complex_H0_of_fibre_H1_zero
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    (C : ℕ → ModuleCat.{u} R)
    (δ : ∀ i, C i →ₗ[R] C (i + 1))
    (hδ : ∀ i, (δ (i + 1)).comp (δ i) = 0)
    (hC : ∀ i, Module.Finite R (C i) ∧ Module.Projective R (C i))
    (hbound : ∃ N : ℕ, ∀ i, N ≤ i → Subsingleton (C i))
    (hH1 : ∀ p : PrimeSpectrum R,
      Subsingleton
        (LinearMap.ker ((δ 1).baseChange p.asIdeal.ResidueField) ⧸
          (LinearMap.range ((δ 0).baseChange p.asIdeal.ResidueField)).comap
            (LinearMap.ker ((δ 1).baseChange p.asIdeal.ResidueField)).subtype)) :
    Module.Finite R (LinearMap.ker (δ 0)) ∧
    Module.Projective R (LinearMap.ker (δ 0)) := by
  letI := (hC 0).1
  letI := (hC 0).2
  letI := (hC 1).1
  letI := (hC 1).2
  letI := (hC 2).1
  letI := (hC 2).2
  exact finite_projective_kernel_of_fibre_H1_zero (δ 0) (δ 1) (hδ 0) hH1

#print axioms finite_projective_kernel_of_fibre_H1_zero
#print axioms finite_projective_complex_H0_of_fibre_H1_zero
end HodgeLean.Foundations.Library.BaseChange
