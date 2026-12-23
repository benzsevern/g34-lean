module

public import HodgeLean.Foundations.Library.BaseChange.LocalKernelProjectivity
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.LinearAlgebra.TensorProduct.Tower

@[expose] public section

/-! # Projectivity detected by residue-field injections -/
noncomputable section
open scoped TensorProduct
open TensorProduct
namespace HodgeLean.Foundations.Library.BaseChange

/-- Injectivity is unchanged by cancelling successive scalar extensions. -/
theorem baseChange_baseChange_injective_iff {R S K M N : Type*}
    [CommRing R] [CommRing S] [Algebra R S] [CommRing K] [Algebra S K]
    [Algebra R K] [IsScalarTower R S K]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) :
    Function.Injective ((f.baseChange S).baseChange K) ↔
      Function.Injective (f.baseChange K) := by
  let eM := AlgebraTensorModule.cancelBaseChange R S K K M
  let eN := AlgebraTensorModule.cancelBaseChange R S K K N
  have he : eN.toLinearMap.comp ((f.baseChange S).baseChange K) =
      (f.baseChange K).comp eM.toLinearMap := by
    ext k s m
    rfl
  constructor
  · intro h x y hxy
    apply eM.symm.injective
    apply h
    apply eN.injective
    have hx := LinearMap.congr_fun he (eM.symm x)
    have hy := LinearMap.congr_fun he (eM.symm y)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply] at hx hy
    exact hx.trans (hxy.trans hy.symm)
  · intro h x y hxy
    apply eM.injective
    apply h
    exact (LinearMap.congr_fun he x).symm.trans
      ((congrArg eN hxy).trans (LinearMap.congr_fun he y))

/-- A finite module admitting fibrewise injections into a finite projective
module is projective.
Source: Mathlib, IsLocalRing.split_injective_iff_lTensor_residueField_injective
and Module.projective_of_localization_maximal'. -/
theorem projective_of_residueField_injective
    {R M N : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N] [Module.Projective R N]
    (f : M →ₗ[R] N)
    (h : ∀ p : PrimeSpectrum R, Function.Injective (f.baseChange p.asIdeal.ResidueField)) :
    Module.Projective R M := by
  letI := Module.finitePresentation_of_finite R M
  apply Module.projective_of_localization_maximal'
    (Rₚ := fun p _ => Localization.AtPrime p)
    (Mₚ := fun p _ => Localization.AtPrime p ⊗[R] M)
    (fun p _ => TensorProduct.mk R (Localization.AtPrime p) M 1)
  intro p hp
  letI := hp
  let S := Localization.AtPrime p
  letI : Module.Free S (S ⊗[R] N) := Module.free_of_flat_of_isLocalRing
  have hi : Function.Injective ((f.baseChange S).baseChange p.ResidueField) :=
    (baseChange_baseChange_injective_iff (S := S) (K := p.ResidueField) f).mpr (h ⟨p, inferInstance⟩)
  obtain ⟨g, hg⟩ :=
    (IsLocalRing.split_injective_iff_lTensor_residueField_injective (f.baseChange S)).mpr hi
  exact Module.Projective.of_split (f.baseChange S) g hg

#print axioms baseChange_baseChange_injective_iff
#print axioms projective_of_residueField_injective
end HodgeLean.Foundations.Library.BaseChange
