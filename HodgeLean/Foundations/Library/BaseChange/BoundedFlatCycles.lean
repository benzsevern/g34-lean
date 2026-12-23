module

public import HodgeLean.Foundations.Library.BaseChange.FlatKernel
public import Mathlib.Algebra.Category.ModuleCat.Basic

@[expose] public section

noncomputable section
namespace HodgeLean.Foundations.Library.BaseChange
universe u

/-- Descending induction makes the cycles of a bounded exact flat complex flat.
Source: Hartshorne, Algebraic Geometry, III.12.1, bounded flat complexes. -/
theorem bounded_flat_exact_cycles_flat
    {R : Type u} [CommRing R]
    (C : ℕ → ModuleCat.{u} R)
    (δ : ∀ i, C i →ₗ[R] C (i + 1))
    (hflat : ∀ i, Module.Flat R (C i))
    (hbound : ∃ N : ℕ, ∀ i, N ≤ i → Subsingleton (C i))
    (hex : ∀ i, LinearMap.range (δ i) = LinearMap.ker (δ (i + 1))) :
    ∀ i, Module.Flat R (LinearMap.ker (δ i)) := by
  obtain ⟨N, hN⟩ := hbound
  have step (i : ℕ) [Module.Flat R (LinearMap.ker (δ (i + 1)))] :
      Module.Flat R (LinearMap.ker (δ i)) := by
    letI := hflat i
    let q := (δ i).codRestrict (LinearMap.ker (δ (i + 1))) (by
      intro x
      rw [← hex i]
      exact LinearMap.mem_range_self _ x)
    have hq : Function.Surjective q := by
      intro y
      obtain ⟨x, hx⟩ := (show y.val ∈ LinearMap.range (δ i) by rw [hex i]; exact y.property)
      exact ⟨x, Subtype.ext hx⟩
    have hf := TwoChartCech.flat_kernel_of_surjective q hq
    have hk : LinearMap.ker q = LinearMap.ker (δ i) := LinearMap.ker_codRestrict _ _ _
    exact hk ▸ hf
  intro i
  have descend : ∀ k i, N ≤ i + k → Module.Flat R (LinearMap.ker (δ i)) := by
    intro k
    induction k with
    | zero =>
      intro i hi
      letI := hN i hi
      letI : Subsingleton (LinearMap.ker (δ i)) := inferInstance
      letI : Module.Free R (LinearMap.ker (δ i)) := Module.Free.of_subsingleton R _
      exact Module.Flat.of_free
    | succ k ih =>
      intro i hi
      letI := ih (i + 1) (by omega)
      exact step i
  exact descend N i (by omega)

#print axioms bounded_flat_exact_cycles_flat
end HodgeLean.Foundations.Library.BaseChange
