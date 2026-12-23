module

public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-! # The trace map on an orthogonal filtration quotient
-/
noncomputable section
namespace HodgeLean.Foundations.Motives
set_option maxHeartbeats 200000

/-- Restrict a perfect pairing to the second subspace and descend its first
argument through an orthogonal subspace. -/
def quotientTraceMap
    {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (E : V ≃ₗ[K] Module.Dual K W) (F : Submodule K V) (G : Submodule K W)
    (horth : ∀ x ∈ F, ∀ y ∈ G, E x y = 0) :
    (V ⧸ F) →ₗ[K] Module.Dual K G :=
  F.liftQ (G.dualRestrict.comp E.toLinearMap) (by
    intro x hx
    apply LinearMap.ext
    intro y
    exact horth x hx y y.property)

example {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (E : V ≃ₗ[K] Module.Dual K W) (F : Submodule K V) (G : Submodule K W)
    (horth : ∀ x ∈ F, ∀ y ∈ G, E x y = 0) (x : V) (y : G) :
    quotientTraceMap E F G horth (F.mkQ x) y = E x y := rfl

/-- Every functional on the second subspace is represented by a quotient class. -/
theorem quotientTraceMap_surjective
    {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (E : V ≃ₗ[K] Module.Dual K W) (F : Submodule K V) (G : Submodule K W)
    (horth : ∀ x ∈ F, ∀ y ∈ G, E x y = 0) :
    Function.Surjective (quotientTraceMap E F G horth) := by
  intro φ
  obtain ⟨ψ, rfl⟩ := Subspace.dualRestrict_surjective (W := G) φ
  refine ⟨F.mkQ (E.symm ψ), ?_⟩
  change G.dualRestrict (E (E.symm ψ)) = G.dualRestrict ψ
  rw [E.apply_symm_apply]

/-- The reverse dimension bound is equivalent to injectivity of the quotient trace. -/
theorem quotientTraceMap_injective_iff_dimension_ge
    {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    [FiniteDimensional K V] [FiniteDimensional K W]
    (E : V ≃ₗ[K] Module.Dual K W) (F : Submodule K V) (G : Submodule K W)
    (horth : ∀ x ∈ F, ∀ y ∈ G, E x y = 0) :
    Function.Injective (quotientTraceMap E F G horth) ↔
      Module.finrank K W ≤ Module.finrank K F + Module.finrank K G := by
  have hambient := E.finrank_eq
  rw [Subspace.dual_finrank_eq] at hambient
  have hquot := Submodule.finrank_quotient_add_finrank F
  have hsurj := quotientTraceMap_surjective E F G horth
  have hupper := LinearMap.finrank_le_finrank_of_surjective hsurj
  rw [Subspace.dual_finrank_eq] at hupper
  constructor
  · intro hinj
    have h := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Subspace.dual_finrank_eq] at h
    omega
  · intro hdim
    have heq : Module.finrank K (V ⧸ F) = Module.finrank K (Module.Dual K G) := by
      rw [Subspace.dual_finrank_eq]
      omega
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mpr hsurj

#print axioms quotientTraceMap_injective_iff_dimension_ge
#print axioms quotientTraceMap_surjective
end HodgeLean.Foundations.Motives
