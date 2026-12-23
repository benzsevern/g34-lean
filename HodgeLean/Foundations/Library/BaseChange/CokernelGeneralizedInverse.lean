module

public import HodgeLean.Foundations.Library.BaseChange.ProjectiveCokernelKernel

@[expose] public section

/-! # Splitting a differential with projective cokernel -/
noncomputable section
namespace HodgeLean.Foundations.Library.BaseChange

/-- A projective cokernel splits the image inclusion, and a projective image
splits the original map onto its image.
Source: Hartshorne, Algebraic Geometry, III.12.7–12.11, finite-complex algebra. -/
theorem exists_generalizedInverse_of_projective_cokernel
    {R P Q : Type*} [CommRing R]
    [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q] [Module.Projective R Q]
    (d : P →ₗ[R] Q) [Module.Projective R (Q ⧸ LinearMap.range d)] :
    ∃ a : Q →ₗ[R] P, (d.comp a).comp d = d := by
  have hs := (Function.Exact.split_tfae
    (LinearMap.exact_subtype_mkQ (LinearMap.range d))
    Subtype.val_injective (Submodule.mkQ_surjective _)).out 1 2
  obtain ⟨r, hr⟩ := hs.mp
    (Module.projective_lifting_property _ _ (Submodule.mkQ_surjective _))
  letI : Module.Projective R (LinearMap.range d) := Module.Projective.of_split _ r hr
  have hd : Function.Surjective d.rangeRestrict := fun ⟨x, y, hy⟩ =>
    ⟨y, Subtype.ext hy⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property d.rangeRestrict
    LinearMap.id hd
  refine ⟨s.comp r, ?_⟩
  ext x
  have hrd : r (d x) = d.rangeRestrict x :=
    LinearMap.congr_fun hr (d.rangeRestrict x)
  change d (s (r (d x))) = d x
  rw [hrd]
  exact congrArg Subtype.val (LinearMap.congr_fun hs (d.rangeRestrict x))

#print axioms exists_generalizedInverse_of_projective_cokernel
end HodgeLean.Foundations.Library.BaseChange
