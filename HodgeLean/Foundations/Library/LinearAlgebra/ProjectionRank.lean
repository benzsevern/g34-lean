module

public import HodgeLean.Foundations.Library.LinearAlgebra.ContinuousIdempotents
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

/-! # Rank retention for continuous families of projections -/

noncomputable section
open Filter Topology
namespace HodgeLean.Foundations.Library

/-- An invertible intertwiner transports the entire range of an operator. -/
theorem intertwiner_map_range
    {E : Type*} [AddCommGroup E] [Module ℂ E]
    (p q : E →ₗ[ℂ] E) (t : E ≃ₗ[ℂ] E)
    (h : p.comp t.toLinearMap = t.toLinearMap.comp q) :
    (LinearMap.range q).map t.toLinearMap = LinearMap.range p := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨t y, LinearMap.congr_fun h y⟩
  · rintro _ ⟨y, rfl⟩
    refine ⟨q (t.symm y), ⟨t.symm y, rfl⟩, ?_⟩
    exact (LinearMap.congr_fun h (t.symm y)).symm.trans
      (congrArg p (t.apply_symm_apply y))

/-- Invertible intertwining preserves the dimension of the range. -/
theorem intertwiner_finrank_range
    {E : Type*} [AddCommGroup E] [Module ℂ E]
    (p q : E →ₗ[ℂ] E) (t : E ≃ₗ[ℂ] E)
    (h : p.comp t.toLinearMap = t.toLinearMap.comp q) :
    Module.finrank ℂ (LinearMap.range p) =
      Module.finrank ℂ (LinearMap.range q) := by
  have he := (Submodule.equivMapOfInjective t.toLinearMap t.injective
    (LinearMap.range q)).finrank_eq
  rw [intertwiner_map_range p q t h] at he
  exact he.symm

/-- The rank of a continuous projection family is constant near a point.
The assertion includes the rank-zero and full-rank projections. -/
theorem continuous_idempotent_local_finrank
    {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (p : X → E →L[ℂ] E) (a : X) (hc : ContinuousAt p a)
    (hp : ∀ᶠ x in 𝓝 a, p x * p x = p x)
    (ha : p a * p a = p a) :
    ∀ᶠ x in 𝓝 a, Module.finrank ℂ (LinearMap.range (p x).toLinearMap) =
      Module.finrank ℂ (LinearMap.range (p a).toLinearMap) := by
  filter_upwards [continuous_idempotent_local_intertwiner p a hc hp ha] with x hx
  obtain ⟨t, ht⟩ := hx
  exact intertwiner_finrank_range (p x).toLinearMap (p a).toLinearMap
    (ContinuousLinearEquiv.ofUnit t).toLinearEquiv
    (congrArg ContinuousLinearMap.toLinearMap ht)

#print axioms intertwiner_map_range
#print axioms intertwiner_finrank_range
#print axioms continuous_idempotent_local_finrank
end HodgeLean.Foundations.Library
