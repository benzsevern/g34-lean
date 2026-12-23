module

public import HodgeLean.Foundations.Library.BaseChange.FlatKernel
public import Mathlib.Algebra.Category.ModuleCat.Basic

@[expose] public section

noncomputable section
namespace HodgeLean.Foundations.Library.BaseChange
universe u

/-- Tensoring an exact complex preserves exactness if all its cycles are flat.
Source: Hartshorne, Algebraic Geometry, III.12.1, universal exactness of flat complexes. -/
theorem baseChange_exact_of_flat_cycles
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (C : ℕ → ModuleCat.{u} R)
    (δ : ∀ i, C i →ₗ[R] C (i + 1))
    (hex : ∀ i, LinearMap.range (δ i) = LinearMap.ker (δ (i + 1)))
    (hcycles : ∀ i, Module.Flat R (LinearMap.ker (δ i))) :
    ∀ i, LinearMap.range ((δ i).baseChange A) =
      LinearMap.ker ((δ (i + 1)).baseChange A) := by
  intro i
  let q := (δ (i + 1)).codRestrict (LinearMap.ker (δ (i + 2))) (by
    intro x
    rw [← hex (i + 1)]
    exact LinearMap.mem_range_self _ x)
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨x, hx⟩ := (show y.val ∈ LinearMap.range (δ (i + 1)) by
      rw [hex (i + 1)]; exact y.property)
    exact ⟨x, Subtype.ext hx⟩
  have hk : LinearMap.ker q = LinearMap.ker (δ (i + 1)) :=
    LinearMap.ker_codRestrict _ _ _
  have he : Function.Exact (δ i) q := by
    apply LinearMap.exact_iff.mpr
    exact hk.trans (hex i).symm
  have ht := lTensor_exact A he hq
  -- The next cycle inclusion is universally injective because its cokernel is flat.
  let qnext := (δ (i + 2)).codRestrict (LinearMap.ker (δ (i + 3))) (by
    intro x
    rw [← hex (i + 2)]
    exact LinearMap.mem_range_self _ x)
  have hqn : Function.Surjective qnext := by
    intro y
    obtain ⟨x, hx⟩ := (show y.val ∈ LinearMap.range (δ (i + 2)) by
      rw [hex (i + 2)]; exact y.property)
    exact ⟨x, Subtype.ext hx⟩
  letI := hcycles (i + 3)
  have hn := LinearMap.lTensor_injective_of_exact_of_flat qnext hqn
    (LinearMap.ker (δ (i + 2))).subtype
    (LinearMap.ker (δ (i + 2))).subtype_injective
    (by
      have hkn : LinearMap.ker qnext = LinearMap.ker (δ (i + 2)) :=
        LinearMap.ker_codRestrict _ _ _
      rw [← hkn]
      exact qnext.exact_subtype_ker_map) A
  have hd : (δ (i + 1)).lTensor A =
      ((LinearMap.ker (δ (i + 2))).subtype.lTensor A).comp (q.lTensor A) := by
    ext a x
    rfl
  symm
  apply LinearMap.exact_iff.mp
  change Function.Exact ((δ i).lTensor A) ((δ (i + 1)).lTensor A)
  rw [hd]
  exact ht.comp_injective _ hn (map_zero _)

#print axioms baseChange_exact_of_flat_cycles
end HodgeLean.Foundations.Library.BaseChange
