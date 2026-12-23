module

public import HodgeLean.Foundations.Program.G34Native.PeripheralIntervalActions
public import Mathlib.Algebra.Group.End
public import Lean.Elab.Tactic.Omega
public import HodgeLean.Foundations.Program.G34Native.PeripheralNormalizedFreeAction
public import HodgeLean.Foundations.Program.G34Native.PeripheralIntervalTransport
public import HodgeLean.Foundations.Program.G34Native.PeripheralFreeIntervalGeneration

@[expose] public section

/-! # Algebraic generation for a sphere presentation -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The product-fixing form of Artin generation, with the final sphere generator
retained literally. All intervals avoid that final puncture.
Source: Artin, Theory of Braids, Annals of Mathematics 48 (1947), 101–126,
Theorems 15–16; Farb–Margalit, §9.3, pure generators. -/
theorem peripheral_normalized_interval_generation_aux {A : Type} [Group A] {r : ℕ}
    (hr : 3 ≤ r) (δ : Fin r → A)
    (hp : (List.ofFn δ).reverse.prod = 1)
    (hu : ∀ (H : Type) [Group H] (v : Fin r → H),
      (List.ofFn v).reverse.prod = 1 →
      ∃! φ : A →* H, ∀ j, φ (δ j) = v j)
    (k : Fin r) (hk : k.val + 1 = r)
    (β : A ≃* A) (hc : ∀ j, IsConj (δ j) (β (δ j)))
    (hfix : β (δ k) = δ k) :
    ∃ w : List (PeripheralIntervalAction δ),
      (∀ s ∈ w, s.right < k) ∧ ∀ x, β x = peripheralActionWord w x := by
  cases r with
  | zero => omega
  | succ n =>
      have hk' : k = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
      subst k
      obtain ⟨e, γ, he, hcγ, hbγ, hγ⟩ :=
        peripheral_normalized_free_action δ hp hu β hc hfix
      have ht := peripheral_free_sphere_equiv_on_tuple δ hp e he
      have hback : ∀ j, e.symm (peripheralFreeSphereTuple n j) = δ j := by
        intro j
        rw [← ht j, e.symm_apply_apply]
      obtain ⟨w, hw, hword⟩ := peripheral_free_interval_generation_aux (by omega) γ hcγ hbγ
      refine ⟨w.map (fun s => s.map e.symm hback), ?_, ?_⟩
      · intro s hs
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
        exact hw t ht
      · intro x
        have hx := peripheral_action_word_map e.symm hback w (e x)
        rw [e.symm_apply_apply] at hx
        rw [hx, ← hword, hγ, e.symm_apply_apply]

/-- A peripheral-preserving automorphism is an interval-twist word modulo an inner map.
This uses the full presentation, rather than only the relation among the generators.
Source: Artin, Theory of Braids, Annals of Mathematics 48 (1947), 101–126; Farb–Margalit, A Primer on Mapping Class Groups, §§9.1–9.3,
the Artin representation and pure braid generators, with the sphere relation. -/
theorem peripheral_interval_generation_aux {A : Type} [Group A] {r : ℕ}
    (hr : 3 ≤ r) (δ : Fin r → A)
    (hp : (List.ofFn δ).reverse.prod = 1)
    (hu : ∀ (H : Type) [Group H] (v : Fin r → H),
      (List.ofFn v).reverse.prod = 1 →
      ∃! φ : A →* H, ∀ j, φ (δ j) = v j)
    (α : A ≃* A) (hc : ∀ j, IsConj (δ j) (α (δ j))) :
    ∃ (w : List (PeripheralIntervalAction δ)) (g : A),
      ∀ x, α x = g * peripheralActionWord w x * g⁻¹ := by
  let k : Fin r := ⟨r - 1, by omega⟩
  obtain ⟨a, ha⟩ := isConj_iff.mp (hc k)
  let β : A ≃* A := α.trans (MulAut.conj a⁻¹)
  have hβ : ∀ x, β x = a⁻¹ * α x * (a⁻¹)⁻¹ := by
    intro x
    rfl
  have hcβ : ∀ j, IsConj (δ j) (β (δ j)) := by
    intro j
    exact (hc j).trans (isConj_iff.mpr ⟨a⁻¹, (hβ (δ j)).symm⟩)
  have hfix : β (δ k) = δ k := by
    rw [hβ, ← ha]
    group
  obtain ⟨w, _, hw⟩ := peripheral_normalized_interval_generation_aux hr δ hp hu
    k (by dsimp only [k]; omega) β hcβ hfix
  refine ⟨w, a, ?_⟩
  intro x
  rw [← hw, hβ]
  group

end HodgeLean.Foundations.Program.G34Native
