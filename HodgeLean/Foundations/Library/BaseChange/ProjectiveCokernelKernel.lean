module

public import HodgeLean.Foundations.Library.BaseChange.GeneralizedInverseKernel
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Exact

@[expose] public section

/-! # Projectivity of a kernel from projectivity of the actual cokernel -/
noncomputable section
namespace HodgeLean.Foundations.Library.BaseChange

/-- Two successive short exact sequences split when the original cokernel
and the original source and target are projective. -/
theorem projective_kernel_of_projective_cokernel
    {R P Q : Type*} [CommRing R]
    [AddCommGroup P] [Module R P] [Module.Projective R P]
    [AddCommGroup Q] [Module R Q] [Module.Projective R Q]
    (d : P →ₗ[R] Q) [Module.Projective R (Q ⧸ LinearMap.range d)] :
    Module.Projective R (LinearMap.ker d) := by
  haveI : Module.Projective R (LinearMap.range d) := by
    have hs := (Function.Exact.split_tfae
      (LinearMap.exact_subtype_mkQ (LinearMap.range d))
      Subtype.val_injective (Submodule.mkQ_surjective _)).out 1 2
    obtain ⟨r, hr⟩ := hs.mp
      (Module.projective_lifting_property _ _ (Submodule.mkQ_surjective _))
    exact Module.Projective.of_split _ r hr
  have he : Function.Exact (LinearMap.ker d).subtype d.rangeRestrict := by
    rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, Submodule.range_subtype]
  have hd : Function.Surjective d.rangeRestrict := fun ⟨x, y, hy⟩ => ⟨y, Subtype.ext hy⟩
  have hs := (Function.Exact.split_tfae he
    Subtype.val_injective hd).out 1 2
  obtain ⟨r, hr⟩ := hs.mp
    (Module.projective_lifting_property _ _ hd)
  exact Module.Projective.of_split _ r hr

#print axioms projective_kernel_of_projective_cokernel
end HodgeLean.Foundations.Library.BaseChange
