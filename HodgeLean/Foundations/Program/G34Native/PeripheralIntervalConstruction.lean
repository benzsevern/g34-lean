module

public import HodgeLean.Foundations.Program.G34Native.PeripheralIntervalRelation
public import HodgeLean.Foundations.Program.G34Native.PeripheralIntervalInverse

@[expose] public section

/-! # Constructing the two signed actions from the sphere presentation -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The sphere presentation constructs an action for every interval and either sign. -/
theorem peripheral_interval_action_exists {A : Type} [Group A] {r : ℕ}
    (δ : Fin r → A) (hp : (List.ofFn δ).reverse.prod = 1)
    (hu : ∀ (H : Type) [Group H] (v : Fin r → H),
      (List.ofFn v).reverse.prod = 1 →
      ∃! φ : A →* H, ∀ j, φ (δ j) = v j)
    (a b : Fin r) (hab : a ≤ b) (negative : Bool) :
    ∃ s : PeripheralIntervalAction δ,
      s.left = a ∧ s.right = b ∧ s.negative = negative := by
  let c := if negative then (peripheralIntervalProduct δ a b)⁻¹
    else peripheralIntervalProduct δ a b
  let v := fun j => if a ≤ j ∧ j ≤ b then c * δ j * c⁻¹ else δ j
  obtain ⟨f, hf, _⟩ := hu A v (peripheral_interval_relation δ a b hab negative hp)
  exact ⟨⟨a, b, hab, negative, f, hf⟩, rfl, rfl, rfl⟩

/-- Every signed interval homomorphism is an equivalence, with the opposite sign as inverse. -/
theorem PeripheralIntervalAction.equiv {A : Type} [Group A] {r : ℕ}
    {δ : Fin r → A} (hp : (List.ofFn δ).reverse.prod = 1)
    (hu : ∀ (H : Type) [Group H] (v : Fin r → H),
      (List.ofFn v).reverse.prod = 1 →
      ∃! φ : A →* H, ∀ j, φ (δ j) = v j)
    (s : PeripheralIntervalAction δ) : ∃ e : A ≃* A, e.toMonoidHom = s.hom := by
  obtain ⟨t, ht₁, ht₂, ht₃⟩ := peripheral_interval_action_exists δ hp hu
    s.left s.right s.ordered (!s.negative)
  have hn : s.negative ≠ t.negative := by
    rw [ht₃]
    cases s.negative <;> decide
  have hst := peripheral_interval_opposite_comp δ hp hu s t ht₁.symm ht₂.symm hn
  have hts := peripheral_interval_opposite_comp δ hp hu t s ht₁ ht₂ hn.symm
  refine ⟨{ toFun := s.hom
            invFun := t.hom
            left_inv := fun x => DFunLike.congr_fun hts x
            right_inv := fun x => DFunLike.congr_fun hst x
            map_mul' := s.hom.map_mul }, rfl⟩

end HodgeLean.Foundations.Program.G34Native
