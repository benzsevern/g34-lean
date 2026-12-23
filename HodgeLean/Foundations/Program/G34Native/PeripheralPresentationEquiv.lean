module

public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section

/-! # Uniqueness of a reversed-product group presentation -/

set_option maxHeartbeats 400000

namespace HodgeLean.Foundations.Program.G34Native

/-- Maps out of a presented group agree when they agree on its named generators. -/
theorem peripheral_presentation_hom_ext {A H : Type} [Group A] [Group H] {r : ℕ}
    (a : Fin r → A) (ha : (List.ofFn a).reverse.prod = 1)
    (hu : ∀ (K : Type) [Group K] (v : Fin r → K),
      (List.ofFn v).reverse.prod = 1 →
      ∃! φ : A →* K, ∀ j, φ (a j) = v j)
    (f g : A →* H) (h : ∀ j, f (a j) = g (a j)) : f = g := by
  have hv : (List.ofFn (fun j => f (a j))).reverse.prod = 1 := by
    simpa only [List.map_ofFn, List.map_reverse, Function.comp_def, map_one] using
      (map_list_prod f (List.ofFn a).reverse).symm.trans (congrArg f ha)
  obtain ⟨φ, _, hφ⟩ := hu H (fun j => f (a j)) hv
  exact (hφ f (fun _ => rfl)).trans (hφ g (fun j => (h j).symm)).symm

/-- Two groups with the same indexed presentation have an equivalence retaining every index. -/
theorem peripheral_presentation_equiv {A B : Type} [Group A] [Group B] {r : ℕ}
    (a : Fin r → A) (b : Fin r → B)
    (ha : (List.ofFn a).reverse.prod = 1)
    (hb : (List.ofFn b).reverse.prod = 1)
    (hua : ∀ (H : Type) [Group H] (v : Fin r → H),
      (List.ofFn v).reverse.prod = 1 →
      ∃! φ : A →* H, ∀ j, φ (a j) = v j)
    (hub : ∀ (H : Type) [Group H] (v : Fin r → H),
      (List.ofFn v).reverse.prod = 1 →
      ∃! φ : B →* H, ∀ j, φ (b j) = v j) :
    ∃ e : A ≃* B, (∀ j, e (a j) = b j) ∧ (∀ j, e.symm (b j) = a j) := by
  obtain ⟨f, hf, _⟩ := hua B b hb
  obtain ⟨g, hg, _⟩ := hub A a ha
  have hgf : g.comp f = MonoidHom.id A :=
    peripheral_presentation_hom_ext a ha hua _ _ (fun j => by
      change g (f (a j)) = a j
      rw [hf, hg])
  have hfg : f.comp g = MonoidHom.id B :=
    peripheral_presentation_hom_ext b hb hub _ _ (fun j => by
      change f (g (b j)) = b j
      rw [hg, hf])
  exact ⟨{ toFun := f, invFun := g,
           left_inv := fun x => DFunLike.congr_fun hgf x,
           right_inv := fun x => DFunLike.congr_fun hfg x,
           map_mul' := f.map_mul }, hf, hg⟩

#print axioms peripheral_presentation_hom_ext
#print axioms peripheral_presentation_equiv

end HodgeLean.Foundations.Program.G34Native
