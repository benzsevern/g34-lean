module

public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section

noncomputable section
namespace HodgeLean.Foundations.Library.BaseChange
universe u
variable {R P₀ P₁ P₂ C₀ C₁ C₂ : Type u} [CommRing R]
  [AddCommGroup P₀] [AddCommGroup P₁] [AddCommGroup P₂]
  [AddCommGroup C₀] [AddCommGroup C₁] [AddCommGroup C₂]
  [Module R P₀] [Module R P₁] [Module R P₂]
  [Module R C₀] [Module R C₁] [Module R C₂]
  (e₀ : P₀ →ₗ[R] P₁) (e₁ : P₁ →ₗ[R] P₂)
  (δ₀ : C₀ →ₗ[R] C₁) (δ₁ : C₁ →ₗ[R] C₂)
  (v₀ : P₀ →ₗ[R] C₀) (v₁ : P₁ →ₗ[R] C₁) (v₂ : P₂ →ₗ[R] C₂)
  (h₀ : δ₀.comp v₀ = v₁.comp e₀) (h₁ : δ₁.comp v₁ = v₂.comp e₁)

/-- The cohomology map induced by the original chain map, on literal
kernels modulo images. It sends each cocycle to its original image. -/
def cohomologyComparison :
    (LinearMap.ker e₁ ⧸ (LinearMap.range e₀).comap (LinearMap.ker e₁).subtype) →ₗ[R]
      (LinearMap.ker δ₁ ⧸ (LinearMap.range δ₀).comap (LinearMap.ker δ₁).subtype) :=
  let f : LinearMap.ker e₁ →ₗ[R] LinearMap.ker δ₁ :=
    (v₁.comp (LinearMap.ker e₁).subtype).codRestrict _ (by
      intro z
      change δ₁ (v₁ z.val) = 0
      rw [← LinearMap.comp_apply, h₁, LinearMap.comp_apply,
        show e₁ z.val = 0 from z.property, map_zero])
  ((LinearMap.range e₀).comap (LinearMap.ker e₁).subtype).mapQ
    ((LinearMap.range δ₀).comap (LinearMap.ker δ₁).subtype) f (by
      intro z hz
      obtain ⟨x, hx⟩ := hz
      refine ⟨v₀ x, ?_⟩
      change δ₀ (v₀ x) = v₁ z.val
      rw [← LinearMap.comp_apply, h₀, LinearMap.comp_apply, hx]
      rfl)

/-- Cone-cycle lifts give bijectivity of the actual induced cohomology map.
Source: Hartshorne, Algebraic Geometry, III.12.1, cone comparison argument. -/
theorem cohomologyComparison_bijective_of_lifts
    (hsurj : ∀ u : LinearMap.ker δ₁,
      ∃ (x : LinearMap.ker e₁) (t : C₀), u.val = v₁ x.val + δ₀ t)
    (hinj : ∀ (t : C₀) (p : LinearMap.ker e₁),
      δ₀ t = v₁ p.val → ∃ x : P₀, e₀ x = p.val) :
    Function.Bijective (cohomologyComparison e₀ e₁ δ₀ δ₁ v₀ v₁ v₂ h₀ h₁) := by
  let B := (LinearMap.range e₀).comap (LinearMap.ker e₁).subtype
  let D := (LinearMap.range δ₀).comap (LinearMap.ker δ₁).subtype
  let f := cohomologyComparison e₀ e₁ δ₀ δ₁ v₀ v₁ v₂ h₀ h₁
  have hf (z : LinearMap.ker e₁) :
      f (B.mkQ z) = D.mkQ ⟨v₁ z.val, by
        change δ₁ (v₁ z.val) = 0
        rw [← LinearMap.comp_apply, h₁, LinearMap.comp_apply,
          show e₁ z.val = 0 from z.property, map_zero]⟩ := rfl
  constructor
  · apply (LinearMap.ker_eq_bot).mp
    apply le_antisymm _ bot_le
    intro z hz
    obtain ⟨p, rfl⟩ := B.mkQ_surjective z
    have hzero : f (B.mkQ p) = 0 := hz
    rw [hf] at hzero
    have hd := (Submodule.Quotient.mk_eq_zero D).mp hzero
    obtain ⟨t, ht⟩ := hd
    have hb : p ∈ B := hinj t p ht
    exact (Submodule.Quotient.mk_eq_zero B).mpr hb
  · intro z
    obtain ⟨u, rfl⟩ := D.mkQ_surjective z
    obtain ⟨x, t, ht⟩ := hsurj u
    refine ⟨B.mkQ x, ?_⟩
    rw [hf]
    apply (Submodule.Quotient.eq D).mpr
    change v₁ x.val - u.val ∈ LinearMap.range δ₀
    refine ⟨-t, ?_⟩
    rw [map_neg, ht]
    rw [sub_add_eq_sub_sub, sub_self, zero_sub]

#print axioms cohomologyComparison
#print axioms cohomologyComparison_bijective_of_lifts
end HodgeLean.Foundations.Library.BaseChange
