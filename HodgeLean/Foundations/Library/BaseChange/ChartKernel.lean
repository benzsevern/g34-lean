module

public import HodgeLean.Ported.NYLL.SchemeTheory.Cohomology.Cech.TwoChartCech
public import HodgeLean.Foundations.Library.Curves.Picard.Families.LinearSurjectivityFibres
public import Mathlib.RingTheory.Flat.Equalizer

@[expose] public section

/-! # Kernel comparisons without finite chart modules -/

noncomputable section
open scoped TensorProduct

namespace TwoChartCech

universe u v w
variable {R : Type u} [CommRing R]
  {C₀ C₁ : Type v} [AddCommGroup C₀] [Module R C₀]
  [AddCommGroup C₁] [Module R C₁] (d : C₀ →ₗ[R] C₁)
  (A : Type w) [CommRing A] [Algebra R A]

/-- Flat scalar extension preserves the original kernel comparison, without
any finiteness assumption on the terms. -/
theorem kerBaseChangeHom_bijective_of_flat [Module.Flat R A] :
    Function.Bijective (kerBaseChangeHom d A) := by
  have hi := Module.Flat.lTensor_preserves_injective_linearMap
    (LinearMap.ker d).subtype (LinearMap.ker d).subtype_injective (M := A)
  have he := Module.Flat.lTensor_exact A d.exact_subtype_ker_map
  constructor
  · intro x y h
    exact hi (congrArg Subtype.val h)
  · intro y
    obtain ⟨x, hx⟩ := (he y.val).mp y.property
    exact ⟨x, Subtype.ext hx⟩

/-- A surjective differential with flat target has the original kernel
comparison after every scalar extension. The chart modules may be infinite. -/
theorem kerBaseChangeHom_bijective_of_surjective [Module.Flat R C₁]
    (hd : Function.Surjective d) : Function.Bijective (kerBaseChangeHom d A) := by
  have hi := LinearMap.lTensor_injective_of_exact_of_flat d hd
    (LinearMap.ker d).subtype (LinearMap.ker d).subtype_injective d.exact_subtype_ker_map A
  have he := lTensor_exact A d.exact_subtype_ker_map hd
  constructor
  · intro x y h
    exact hi (congrArg Subtype.val h)
  · intro y
    obtain ⟨x, hx⟩ := (he y.val).mp y.property
    exact ⟨x, Subtype.ext hx⟩

/-- Finite cokernel suffices to detect surjectivity in all residue fields;
the target itself need not be finite over the base. -/
theorem surjective_of_residueField_coker_zero
    [Module.Finite R (C₁ ⧸ LinearMap.range d)]
    (h : ∀ p : PrimeSpectrum R,
      Subsingleton (p.asIdeal.ResidueField ⊗[R] (C₁ ⧸ LinearMap.range d))) :
    Function.Surjective d := by
  have he : Module.support R (C₁ ⧸ LinearMap.range d) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro p
    rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct]
    exact not_nontrivial_iff_subsingleton.mpr (h p)
  haveI : Subsingleton (C₁ ⧸ LinearMap.range d) := Module.support_eq_empty_iff.mp he
  exact LinearMap.range_eq_top.mp (Submodule.Quotient.subsingleton_iff.mp inferInstance)

end TwoChartCech
