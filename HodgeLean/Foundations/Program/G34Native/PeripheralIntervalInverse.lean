module

public import HodgeLean.Foundations.Program.G34Native.PeripheralIntervalBoundary

@[expose] public section

/-! # Opposite signs give inverse interval actions -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- Two actions on the same interval with opposite signs cancel on the whole group. -/
theorem peripheral_interval_opposite_comp {A : Type} [Group A] {r : ℕ}
    (δ : Fin r → A) (hp : (List.ofFn δ).reverse.prod = 1)
    (hu : ∀ (H : Type) [Group H] (v : Fin r → H),
      (List.ofFn v).reverse.prod = 1 →
      ∃! φ : A →* H, ∀ j, φ (δ j) = v j)
    (s t : PeripheralIntervalAction δ)
    (hl : s.left = t.left) (hr : s.right = t.right)
    (hn : s.negative ≠ t.negative) : s.hom.comp t.hom = MonoidHom.id A := by
  apply peripheral_presentation_hom_ext δ hp hu
  intro j
  change s.hom (t.hom (δ j)) = δ j
  have hb : s.hom (peripheralIntervalProduct δ t.left t.right) =
      peripheralIntervalProduct δ t.left t.right := by
    rw [← hl, ← hr]
    exact s.boundary
  by_cases hj : t.left ≤ j ∧ j ≤ t.right
  · have hj' : s.left ≤ j ∧ j ≤ s.right := by simpa only [hl, hr] using hj
    rw [t.on_generator, ite_eq_left hj]
    cases hs : s.negative <;> cases ht : t.negative
    all_goals try exact False.elim (hn (hs.trans ht.symm))
    all_goals simp only [Bool.false_eq_true, ite_true, ite_false,
      map_mul, map_inv, hb, s.on_generator, ite_eq_left hj', hs, ht, hl, hr, ite_eq_left hj]
    all_goals group
  · rw [t.outside j hj, s.outside j (by simpa only [hl, hr] using hj)]

end HodgeLean.Foundations.Program.G34Native
