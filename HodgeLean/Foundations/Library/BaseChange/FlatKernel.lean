module

public import HodgeLean.Foundations.Library.BaseChange.ChartKernel
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

@[expose] public section

/-! # Finite flat kernels of two-term chart complexes -/

noncomputable section
open scoped TensorProduct

namespace TwoChartCech

universe u v
variable {R : Type u} [CommRing R]
  {C₀ C₁ : Type v} [AddCommGroup C₀] [Module R C₀]
  [AddCommGroup C₁] [Module R C₁] (d : C₀ →ₗ[R] C₁)

/-- A surjective map between flat modules has flat kernel, even when its
terms are not finite over the coefficient ring. -/
theorem flat_kernel_of_surjective [Module.Flat R C₀] [Module.Flat R C₁]
    (hd : Function.Surjective d) : Module.Flat R (LinearMap.ker d) := by
  apply Module.Flat.iff_rTensor_preserves_injective_linearMap.mpr
  intro N N' _ _ _ _ φ hφ
  have hi := LinearMap.lTensor_injective_of_exact_of_flat d hd
    (LinearMap.ker d).subtype (LinearMap.ker d).subtype_injective d.exact_subtype_ker_map N
  have hφ' := Module.Flat.rTensor_preserves_injective_linearMap φ hφ (M := C₀)
  have hc : ((LinearMap.ker d).subtype.lTensor N').comp (φ.rTensor (LinearMap.ker d)) =
      (φ.rTensor C₀).comp ((LinearMap.ker d).subtype.lTensor N) := by
    ext n k
    rfl
  intro x y h
  apply hi
  apply hφ'
  change ((φ.rTensor C₀).comp ((LinearMap.ker d).subtype.lTensor N)) x =
    ((φ.rTensor C₀).comp ((LinearMap.ker d).subtype.lTensor N)) y
  rw [← hc]
  exact congrArg ((LinearMap.ker d).subtype.lTensor N') h

/-- Finite presentation of degree-zero cohomology promotes this flat
kernel to a projective module. No finite chart-term hypothesis is needed. -/
theorem projective_kernel_of_surjective_of_finitePresentation
    [Module.Flat R C₀] [Module.Flat R C₁]
    [Module.FinitePresentation R (LinearMap.ker d)] (hd : Function.Surjective d) :
    Module.Projective R (LinearMap.ker d) := by
  letI := flat_kernel_of_surjective d hd
  exact Module.Flat.projective_of_finitePresentation

/-- A finitely presented degree-zero kernel has a principal open free
frame around each prime when its chart differential is a flat surjection. -/
theorem local_frames_kernel_of_surjective
    [Module.Flat R C₀] [Module.Flat R C₁]
    [Module.FinitePresentation R (LinearMap.ker d)] (hd : Function.Surjective d)
    (p : PrimeSpectrum R) :
    ∃ a : R, a ∉ p.asIdeal ∧
      Module.Free (Localization.Away a) (LocalizedModule.Away a (LinearMap.ker d)) := by
  let K := LinearMap.ker d
  letI : Module.Projective R K := projective_kernel_of_surjective_of_finitePresentation d hd
  have hp : p ∈ Module.freeLocus R K := by
    rw [Module.freeLocus_eq_univ]
    trivial
  letI : Module.Free (Localization.AtPrime p.asIdeal)
      (LocalizedModule.AtPrime p.asIdeal K) := hp
  obtain ⟨a, ha, hf, _⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    p.asIdeal.primeCompl (LocalizedModule.mkLinearMap p.asIdeal.primeCompl K)
    (Localization.AtPrime p.asIdeal)
  exact ⟨a, ha, hf⟩

end TwoChartCech
