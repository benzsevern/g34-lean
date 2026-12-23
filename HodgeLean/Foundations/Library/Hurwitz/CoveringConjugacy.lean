module

public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

/-! # Normalized conjugacies of connected coverings -/
noncomputable section
namespace HodgeLean.Foundations.Library.Hurwitz

variable {E F X Y : Type*} [TopologicalSpace E] [TopologicalSpace F]
  [TopologicalSpace X] [TopologicalSpace Y]

/-- Forward and reverse lifts of inverse base homeomorphisms are inverse
once they agree at one chosen point in each connected covering space.
Source: Hatcher, Algebraic Topology, Proposition 1.34 (uniqueness of lifts). -/
def coveringConjugacy [PreconnectedSpace E] [PreconnectedSpace F]
    {p : E → X} {q : F → Y} (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (h : X ≃ₜ Y) (f : C(E, F)) (g : C(F, E))
    (hf : ∀ z, q (f z) = h (p z)) (hg : ∀ z, p (g z) = h.symm (q z))
    (e : E) (f₀ : F) (hfe : f e = f₀) (hgf : g f₀ = e) : E ≃ₜ F where
  toFun := f
  invFun := g
  left_inv := by
    have heq : p ∘ (g ∘ f) = p ∘ id := by
      funext z
      change p (g (f z)) = p z
      rw [hg, hf, h.symm_apply_apply]
    have he := hp.eq_of_comp_eq (g.continuous.comp f.continuous) continuous_id
      heq e (by change g (f e) = e; rw [hfe, hgf])
    exact congrFun he
  right_inv := by
    have heq : q ∘ (f ∘ g) = q ∘ id := by
      funext z
      change q (f (g z)) = q z
      rw [hf, hg, h.apply_symm_apply]
    have he := hq.eq_of_comp_eq (f.continuous.comp g.continuous) continuous_id
      heq f₀ (by change f (g f₀) = f₀; rw [hgf, hfe])
    exact congrFun he
  continuous_toFun := f.continuous
  continuous_invFun := g.continuous

/-- A based equality with a specified deck transformation propagates through
an entire connected covering. The deck generator is specified, not chosen.
Source: Hatcher, Algebraic Topology, Proposition 1.34. -/
theorem covering_lift_equivariant [PreconnectedSpace E]
    {p : E → X} {q : F → Y} (hq : IsCoveringMap q)
    (h : X → Y) (f : C(E, F)) (hf : ∀ z, q (f z) = h (p z))
    (d : E ≃ₜ E) (δ : F ≃ₜ F)
    (hd : ∀ z, p (d z) = p z) (hδ : ∀ z, q (δ z) = q z)
    (e : E) (he : f (d e) = δ (f e)) :
    ∀ z, f (d z) = δ (f z) := by
  have hc : q ∘ (f ∘ d) = q ∘ (δ ∘ f) := by
    funext z
    change q (f (d z)) = q (δ (f z))
    rw [hf, hd, hδ, hf]
  exact congrFun (hq.eq_of_comp_eq (f.continuous.comp d.continuous)
    (δ.continuous.comp f.continuous) hc e he)

#print axioms coveringConjugacy
#print axioms covering_lift_equivariant
end HodgeLean.Foundations.Library.Hurwitz
