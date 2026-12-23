module

public import HodgeLean.Foundations.Program.G34Native.PeripheralPresentationEquiv

@[expose] public section

/-! # Moving a reversed-product presentation through a group equivalence -/
set_option maxHeartbeats 400000
namespace HodgeLean.Foundations.Program.G34Native

/-- A group equivalence transports the relation and its full universal property. -/
theorem peripheral_presentation_map {A B : Type} [Group A] [Group B] {r : ℕ}
    (a : Fin r → A) (ha : (List.ofFn a).reverse.prod = 1)
    (hu : ∀ (H : Type) [Group H] (v : Fin r → H),
      (List.ofFn v).reverse.prod = 1 →
      ∃! φ : A →* H, ∀ j, φ (a j) = v j) (e : A ≃* B) :
    (List.ofFn (fun i => e (a i))).reverse.prod = 1 ∧
      ∀ (H : Type) [Group H] (v : Fin r → H),
        (List.ofFn v).reverse.prod = 1 →
        ∃! φ : B →* H, ∀ j, φ (e (a j)) = v j := by
  constructor
  · simpa only [map_list_prod, List.map_reverse, List.map_ofFn, Function.comp_def,
      map_one] using congrArg e ha
  · intro H _ v hv
    obtain ⟨φ, hφ, huniq⟩ := hu H v hv
    refine ⟨φ.comp e.symm.toMonoidHom, ?_, ?_⟩
    · intro j
      simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        e.symm_apply_apply] using hφ j
    · intro ψ hψ
      have heq : ψ.comp e.toMonoidHom = φ := huniq _ hψ
      ext x
      have hx := DFunLike.congr_fun heq (e.symm x)
      simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        e.apply_symm_apply] using hx

#print axioms peripheral_presentation_map
end HodgeLean.Foundations.Program.G34Native
