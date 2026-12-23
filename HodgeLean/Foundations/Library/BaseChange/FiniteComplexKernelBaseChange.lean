module

public import HodgeLean.Foundations.Library.BaseChange.FiniteComplexFibreVanishing
public import HodgeLean.Foundations.Library.BaseChange.CokernelGeneralizedInverse
public import HodgeLean.Foundations.Library.BaseChange.GeneralizedInverseBaseChange

@[expose] public section

/-! # Universal canonical H⁰ comparison from fibre H¹ vanishing -/
noncomputable section
namespace HodgeLean.Foundations.Library.BaseChange
universe u v w

/-- Vanishing fibre H¹ splits the first differential, so the original
canonical kernel comparison is bijective for every coefficient algebra.
Source: Hartshorne, Algebraic Geometry, III.12.7–12.11, finite-complex algebra. -/
theorem kerBaseChangeHom_bijective_of_fibre_H1_zero
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {P Q T : Type v} [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q] [AddCommGroup T] [Module R T]
    [Module.Finite R Q] [Module.Projective R Q]
    [Module.Finite R T] [Module.Projective R T]
    (d : P →ₗ[R] Q) (e : Q →ₗ[R] T) (hde : e.comp d = 0)
    (hH1 : ∀ p : PrimeSpectrum R,
      Subsingleton (LinearMap.ker (e.baseChange p.asIdeal.ResidueField) ⧸
        (LinearMap.range (d.baseChange p.asIdeal.ResidueField)).comap
          (LinearMap.ker (e.baseChange p.asIdeal.ResidueField)).subtype))
    (A : Type w) [CommRing A] [Algebra R A] :
    Function.Bijective (TwoChartCech.kerBaseChangeHom d A) := by
  letI := projective_of_residueField_injective (cokernelNextDifferential d e hde)
    (fun p => cokernelNextDifferential_baseChange_injective d e hde _ (hH1 p))
  obtain ⟨a, ha⟩ := exists_generalizedInverse_of_projective_cokernel d
  exact kerBaseChangeHom_bijective_of_generalizedInverse d a ha A

/-- The canonical H⁰ comparison for the finite complex. Source: Hartshorne, Algebraic Geometry,
III.12.7–12.11, finite-complex algebra. -/
theorem finite_projective_complex_H0_baseChange_of_fibre_H1_zero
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
            (LinearMap.ker ((δ 1).baseChange p.asIdeal.ResidueField)).subtype))
    (A : Type w) [CommRing A] [Algebra R A] :
    Function.Bijective (TwoChartCech.kerBaseChangeHom (δ 0) A) := by
  letI := (hC 1).1
  letI := (hC 1).2
  letI := (hC 2).1
  letI := (hC 2).2
  exact kerBaseChangeHom_bijective_of_fibre_H1_zero (δ 0) (δ 1) (hδ 0) hH1 A

#print axioms kerBaseChangeHom_bijective_of_fibre_H1_zero
#print axioms finite_projective_complex_H0_baseChange_of_fibre_H1_zero
end HodgeLean.Foundations.Library.BaseChange
