module

public import HodgeLean.Foundations.Library.BaseChange.BoundedFlatCycles

@[expose] public section

noncomputable section
namespace HodgeLean.Foundations.Library.BaseChange
universe u

/-- Every original cycle inclusion in an exact bounded flat tail has its
canonical kernel comparison after arbitrary scalar extension.
Source: Hartshorne, Algebraic Geometry, III.12.1, universal exactness. -/
theorem exact_tail_kernel_baseChange_bijective
    {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (C : ℕ → ModuleCat.{u} R)
    (δ : ∀ i, C i →ₗ[R] C (i + 1))
    (hflat : ∀ i, Module.Flat R (C i))
    (hbound : ∃ N : ℕ, ∀ i, N ≤ i → Subsingleton (C i))
    (hex : ∀ i, LinearMap.range (δ i) = LinearMap.ker (δ (i + 1))) :
    ∀ i, Function.Bijective (TwoChartCech.kerBaseChangeHom (δ i) A) := by
  have hcycles := bounded_flat_exact_cycles_flat C δ hflat hbound hex
  have surj (i : ℕ) : Function.Surjective
      ((δ i).codRestrict (LinearMap.ker (δ (i + 1))) (by
        intro x; rw [← hex i]; exact LinearMap.mem_range_self _ x)) := by
    intro y
    obtain ⟨x, hx⟩ := (show y.val ∈ LinearMap.range (δ i) by
      rw [hex i]; exact y.property)
    exact ⟨x, Subtype.ext hx⟩
  let q (i : ℕ) := (δ i).codRestrict (LinearMap.ker (δ (i + 1))) (by
    intro x; rw [← hex i]; exact LinearMap.mem_range_self _ x)
  have hker (i : ℕ) : LinearMap.ker (q i) = LinearMap.ker (δ i) :=
    LinearMap.ker_codRestrict _ _ _
  have he (i : ℕ) : Function.Exact (LinearMap.ker (δ i)).subtype (q i) := by
    rw [← hker i]
    exact (q i).exact_subtype_ker_map
  have hi (i : ℕ) : Function.Injective ((LinearMap.ker (δ i)).subtype.lTensor A) := by
    letI := hcycles (i + 1)
    exact LinearMap.lTensor_injective_of_exact_of_flat (q i) (surj i)
      (LinearMap.ker (δ i)).subtype (LinearMap.ker (δ i)).subtype_injective (he i) A
  intro i
  constructor
  · intro x y h
    exact hi i (congrArg Subtype.val h)
  · intro y
    have hd : (δ i).lTensor A =
        ((LinearMap.ker (δ (i + 1))).subtype.lTensor A).comp ((q i).lTensor A) := by
      ext a x
      rfl
    have hy : (q i).lTensor A y.val = 0 := by
      apply hi (i + 1)
      have h := y.property
      change (δ i).lTensor A y.val = 0 at h
      rw [hd] at h
      exact h.trans (map_zero _).symm
    obtain ⟨x, hx⟩ := (lTensor_exact A (he i) (surj i) y.val).mp hy
    exact ⟨x, Subtype.ext hx⟩

#print axioms exact_tail_kernel_baseChange_bijective
end HodgeLean.Foundations.Library.BaseChange
