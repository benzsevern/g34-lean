module

public import HodgeLean.Foundations.Library.Curves.Picard.Families.FibreGenerators
public import Mathlib.RingTheory.Spectrum.Prime.Module
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness

@[expose] public section

/-! # Open loci of surjective fibre maps
-/

noncomputable section
open TensorProduct
namespace HodgeLean.Foundations.Curves.Picard.Families
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000

theorem linear_lTensor_surjective_iff_coker_subsingleton {R M N : Type*}
    [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (φ : M →ₗ[R] N) (S : Type*) [CommRing S] [Algebra R S] :
    Function.Surjective (φ.lTensor S) ↔ Subsingleton (S ⊗[R] (N ⧸ φ.range)) := by
  constructor
  · intro hs
    apply subsingleton_of_forall_eq 0
    intro z
    obtain ⟨y, rfl⟩ := φ.range.mkQ.lTensor_surjective S (Submodule.mkQ_surjective _) z
    obtain ⟨x, rfl⟩ := hs y
    have hz : φ.range.mkQ.comp φ = 0 := by
      ext x
      exact (Submodule.Quotient.mk_eq_zero φ.range).mpr ⟨x, rfl⟩
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hz]
    simp
  · intro h
    letI := h
    have he : Function.Exact φ φ.range.mkQ := by
      rw [LinearMap.exact_iff]
      exact Submodule.ker_mkQ φ.range
    have ht := lTensor_exact S he (Submodule.mkQ_surjective φ.range)
    rw [LinearMap.exact_iff] at ht
    rw [← LinearMap.range_eq_top, ← ht]
    exact LinearMap.ker_eq_top.mpr (Subsingleton.elim _ _)

/-- The locus of primes where a linear map has surjective residue-field fibre.
Source: Stacks Project, Tag 00L1; the support of the finite cokernel. -/
def linearSurjectivityOpen {R M N : Type*}
    [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module.Finite R N] (φ : M →ₗ[R] N) : TopologicalSpace.Opens (PrimeSpectrum R) :=
  ⟨(Module.support R (N ⧸ φ.range))ᶜ, (Module.isClosed_support (R := R) (M := N ⧸ φ.range)).isOpen_compl⟩

theorem mem_linearSurjectivityOpen {R M N : Type*}
    [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module.Finite R N] (φ : M →ₗ[R] N) (p : PrimeSpectrum R) :
    p ∈ linearSurjectivityOpen φ ↔ Function.Surjective (φ.lTensor p.asIdeal.ResidueField) := by
  change p ∉ Module.support R (N ⧸ φ.range) ↔ _
  rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct,
    not_nontrivial_iff_subsingleton, linear_lTensor_surjective_iff_coker_subsingleton]

end HodgeLean.Foundations.Curves.Picard.Families
