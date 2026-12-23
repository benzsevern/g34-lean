module

public import HodgeLean.Foundations.Program.G34Native.PeripheralIntervalActions

@[expose] public section

/-! # Transport of interval actions and words through an indexed equivalence -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Indexed equivalences retain the boundary's reversed order. -/
theorem peripheral_interval_product_map {A B : Type} [Group A] [Group B] {r : ℕ}
    (δ : Fin r → A) (ε : Fin r → B) (e : A ≃* B)
    (he : ∀ j, e (δ j) = ε j) (a b : Fin r) :
    e (peripheralIntervalProduct δ a b) = peripheralIntervalProduct ε a b := by
  unfold peripheralIntervalProduct
  rw [map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  exact he j

/-- Transport the whole interval action, including endpoints and sign. -/
def PeripheralIntervalAction.map {A B : Type} [Group A] [Group B] {r : ℕ}
    {δ : Fin r → A} {ε : Fin r → B} (s : PeripheralIntervalAction δ)
    (e : A ≃* B) (he : ∀ j, e (δ j) = ε j) : PeripheralIntervalAction ε where
  left := s.left
  right := s.right
  ordered := s.ordered
  negative := s.negative
  hom := e.toMonoidHom.comp (s.hom.comp e.symm.toMonoidHom)
  on_generator j := by
    change e (s.hom (e.symm (ε j))) = _
    rw [← he j, e.symm_apply_apply, s.on_generator]
    split
    · cases hn : s.negative <;>
        simp only [Bool.false_eq_true, ite_false, ite_true, map_mul, map_inv,
          peripheral_interval_product_map δ ε e he]
    · rfl

/-- Word transport intertwines the two group actions at every element. -/
theorem peripheral_action_word_map {A B : Type} [Group A] [Group B] {r : ℕ}
    {δ : Fin r → A} {ε : Fin r → B} (e : A ≃* B) (he : ∀ j, e (δ j) = ε j)
    (w : List (PeripheralIntervalAction δ)) (x : A) :
    peripheralActionWord (w.map (fun s => s.map e he)) (e x) =
      e (peripheralActionWord w x) := by
  induction w with
  | nil => rfl
  | cons s w ih =>
      change e (s.hom (e.symm (peripheralActionWord
        (w.map (fun t => t.map e he)) (e x)))) = e (s.hom (peripheralActionWord w x))
      rw [ih, e.symm_apply_apply]

end HodgeLean.Foundations.Program.G34Native
