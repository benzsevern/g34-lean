module

public import HodgeLean.Foundations.Library.BaseChange.CohomologyComparison

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace HodgeLean.Foundations.Library.BaseChange
universe u

/-- An isomorphism in each of three adjacent degrees identifies the literal
kernel/image quotients by the induced chain map.
Source: Hartshorne, Algebraic Geometry, III.4, cohomology of complexes. -/
def cohomologyEquivOfCochainEquiv
    {R P₀ P₁ P₂ C₀ C₁ C₂ : Type u} [CommRing R]
    [AddCommGroup P₀] [AddCommGroup P₁] [AddCommGroup P₂]
    [AddCommGroup C₀] [AddCommGroup C₁] [AddCommGroup C₂]
    [Module R P₀] [Module R P₁] [Module R P₂]
    [Module R C₀] [Module R C₁] [Module R C₂]
    (e₀ : P₀ →ₗ[R] P₁) (e₁ : P₁ →ₗ[R] P₂)
    (δ₀ : C₀ →ₗ[R] C₁) (δ₁ : C₁ →ₗ[R] C₂)
    (v₀ : P₀ ≃ₗ[R] C₀) (v₁ : P₁ ≃ₗ[R] C₁) (v₂ : P₂ ≃ₗ[R] C₂)
    (h₀ : δ₀.comp v₀.toLinearMap = v₁.toLinearMap.comp e₀)
    (h₁ : δ₁.comp v₁.toLinearMap = v₂.toLinearMap.comp e₁) :
    (LinearMap.ker e₁ ⧸ (LinearMap.range e₀).comap (LinearMap.ker e₁).subtype) ≃ₗ[R]
      (LinearMap.ker δ₁ ⧸ (LinearMap.range δ₀).comap (LinearMap.ker δ₁).subtype) :=
  LinearEquiv.ofBijective _
    (cohomologyComparison_bijective_of_lifts e₀ e₁ δ₀ δ₁
      v₀.toLinearMap v₁.toLinearMap v₂.toLinearMap h₀ h₁ (by
        intro u
        have hx : e₁ (v₁.symm u.val) = 0 := by
          apply v₂.injective
          have h := LinearMap.congr_fun h₁ (v₁.symm u.val)
          change δ₁ (v₁ (v₁.symm u.val)) = v₂ (e₁ (v₁.symm u.val)) at h
          rw [LinearEquiv.apply_symm_apply] at h
          exact h.symm.trans (u.property.trans (map_zero v₂).symm)
        exact ⟨⟨v₁.symm u.val, hx⟩, 0, by
          change u.val = v₁ (v₁.symm u.val) + δ₀ 0
          rw [LinearEquiv.apply_symm_apply, map_zero, add_zero]⟩) (by
        intro t p ht
        refine ⟨v₀.symm t, v₁.injective ?_⟩
        have h := LinearMap.congr_fun h₀ (v₀.symm t)
        change δ₀ (v₀ (v₀.symm t)) = v₁ (e₀ (v₀.symm t)) at h
        rw [LinearEquiv.apply_symm_apply] at h
        exact h.symm.trans ht))

#print axioms cohomologyEquivOfCochainEquiv
end HodgeLean.Foundations.Library.BaseChange
