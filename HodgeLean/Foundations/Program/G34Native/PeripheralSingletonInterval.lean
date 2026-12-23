module

public import HodgeLean.Foundations.Program.G34Native.PeripheralIntervalBoundary
public import Mathlib.Data.List.FinRange

@[expose] public section

/-! # Singleton interval actions -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- A singleton interval has the corresponding generator as its boundary. -/
theorem peripheral_interval_product_singleton {A : Type} [Group A] {r : ℕ}
    (δ : Fin r → A) (a : Fin r) : peripheralIntervalProduct δ a a = δ a := by
  have hfilter : (List.finRange r).filter (fun j => decide (a ≤ j ∧ j ≤ a)) = [a] := by
    have hpred : (fun j : Fin r => decide (a ≤ j ∧ j ≤ a)) =
        (fun j => decide (j = a)) := by
      funext j
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      exact ⟨fun h => le_antisymm h.2 h.1, fun h => h ▸ ⟨le_rfl, le_rfl⟩⟩
    rw [hpred, List.filter_eq]
    simp only [List.count_finRange, List.replicate_one]
  simp only [peripheralIntervalProduct, hfilter, List.reverse_singleton,
    List.map_singleton, List.prod_singleton]

/-- A signed twist about a singleton interval induces the identity homomorphism. -/
theorem peripheral_singleton_interval_hom {A : Type} [Group A] {r : ℕ}
    (δ : Fin r → A) (hp : (List.ofFn δ).reverse.prod = 1)
    (hu : ∀ (H : Type) [Group H] (v : Fin r → H),
      (List.ofFn v).reverse.prod = 1 →
      ∃! φ : A →* H, ∀ j, φ (δ j) = v j)
    (s : PeripheralIntervalAction δ) (hs : s.left = s.right) :
    s.hom = MonoidHom.id A := by
  apply peripheral_presentation_hom_ext δ hp hu
  intro j
  change s.hom (δ j) = δ j
  by_cases hj : j = s.left
  · subst j
    have h := s.boundary
    rw [← hs, peripheral_interval_product_singleton] at h
    exact h
  · apply s.outside
    rw [← hs]
    exact fun h => hj (le_antisymm h.2 h.1)

/-- A unit boundary makes the signed interval homomorphism the identity. -/
theorem peripheral_unit_boundary_interval_hom {A : Type} [Group A] {r : ℕ}
    (δ : Fin r → A) (hp : (List.ofFn δ).reverse.prod = 1)
    (hu : ∀ (H : Type) [Group H] (v : Fin r → H),
      (List.ofFn v).reverse.prod = 1 →
      ∃! φ : A →* H, ∀ j, φ (δ j) = v j)
    (s : PeripheralIntervalAction δ)
    (hs : peripheralIntervalProduct δ s.left s.right = 1) :
    s.hom = MonoidHom.id A := by
  apply peripheral_presentation_hom_ext δ hp hu
  intro j
  rw [s.on_generator, hs]
  simp only [inv_one, one_mul, mul_one, ite_self, MonoidHom.id_apply]

end HodgeLean.Foundations.Program.G34Native
