module

public import HodgeLean.Foundations.Library.BaseChange.FiniteComplexKernelBaseChange

@[expose] public section

/-! # Closed-fibre detection for the first kernel

The local splitting argument only uses maximal ideals. This is the
finite-complex input for a geometric consumer whose fibre information is
given at closed points rather than at every prime.
-/
noncomputable section
open scoped TensorProduct
namespace HodgeLean.Foundations.Library.BaseChange
universe u v w

/-- Vanishing H¹ at maximal residue fields suffices for a finite projective
first kernel and its original canonical comparison over every algebra.
Source: Hartshorne, Algebraic Geometry, III.12.7–12.11;
Mathlib, Module.projective_of_localization_maximal' and
IsLocalRing.split_injective_iff_lTensor_residueField_injective. -/
theorem finite_projective_kernel_baseChange_of_maximal_fibre_H1_zero
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {P Q T : Type v} [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q] [AddCommGroup T] [Module R T]
    [Module.Finite R P] [Module.Projective R P]
    [Module.Finite R Q] [Module.Projective R Q]
    [Module.Finite R T] [Module.Projective R T]
    (d : P →ₗ[R] Q) (e : Q →ₗ[R] T) (hde : e.comp d = 0)
    (hH1 : ∀ (m : Ideal R) [m.IsMaximal],
      Subsingleton (LinearMap.ker (e.baseChange m.ResidueField) ⧸
        (LinearMap.range (d.baseChange m.ResidueField)).comap
          (LinearMap.ker (e.baseChange m.ResidueField)).subtype)) :
    Module.Finite R (LinearMap.ker d) ∧
    Module.Projective R (LinearMap.ker d) ∧
    ∀ (A : Type w) [CommRing A] [Algebra R A],
      Function.Bijective (TwoChartCech.kerBaseChangeHom d A) := by
  let f := cokernelNextDifferential d e hde
  let M := Q ⧸ LinearMap.range d
  letI : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
  have hprojective : Module.Projective R M := by
    apply Module.projective_of_localization_maximal'
      (Rₚ := fun m _ => Localization.AtPrime m)
      (Mₚ := fun m _ => Localization.AtPrime m ⊗[R] M)
      (fun m _ => TensorProduct.mk R (Localization.AtPrime m) M 1)
    intro m hm
    letI := hm
    let S := Localization.AtPrime m
    letI : Module.Free S (S ⊗[R] T) := Module.free_of_flat_of_isLocalRing
    have hi : Function.Injective ((f.baseChange S).baseChange m.ResidueField) :=
      (baseChange_baseChange_injective_iff (S := S) (K := m.ResidueField) f).mpr
        (cokernelNextDifferential_baseChange_injective d e hde _ (hH1 m))
    obtain ⟨g, hg⟩ :=
      (IsLocalRing.split_injective_iff_lTensor_residueField_injective (f.baseChange S)).mpr hi
    exact Module.Projective.of_split (f.baseChange S) g hg
  letI := hprojective
  obtain ⟨a, ha⟩ := exists_generalizedInverse_of_projective_cokernel d
  obtain ⟨hfin, hproj⟩ := finite_projective_kernel_of_generalizedInverse d a ha
  exact ⟨hfin, hproj, fun A _ _ =>
    kerBaseChangeHom_bijective_of_generalizedInverse d a ha A⟩

#print axioms finite_projective_kernel_baseChange_of_maximal_fibre_H1_zero
end HodgeLean.Foundations.Library.BaseChange
