module

public import Mathlib.Algebra.Group.Conj
public import Mathlib.Algebra.BigOperators.Group.List.Basic

public section

namespace HodgeLean.Foundations.Program

theorem RiemannRochTop_presentation_reorder_of_eq_aux {α Γ : Type} [Group Γ]
    {l₁ l₂ : List α} (heq : l₁ = l₂) (γ : α → Γ)
    (hp : (l₁.map γ).prod = 1)
    (hu : ∀ (H : Type) [Group H] (v : α → H), (l₁.map v).prod = 1 →
      ∃! φ : Γ →* H, ∀ a, φ (γ a) = v a) :
    (l₂.map γ).prod = 1 ∧ (∀ a, IsConj (γ a) (γ a)) ∧
    ∀ (H : Type) [Group H] (v : α → H), (l₂.map v).prod = 1 →
      ∃! φ : Γ →* H, ∀ a, φ (γ a) = v a := by
  subst l₂
  exact ⟨hp, fun a ↦ IsConj.refl (γ a), hu⟩

end HodgeLean.Foundations.Program
