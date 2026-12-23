module

public import HodgeLean.Foundations.Program.G34Native.PeripheralIntervalActions
public import Mathlib.GroupTheory.FreeGroup.Basic

@[expose] public section

/-! # Eliminating the final generator from the sphere presentation -/

set_option maxHeartbeats 400000
noncomputable section
namespace HodgeLean.Foundations.Program.G34Native

/-- The final generator is the inverse of the reversed product of the others. -/
theorem peripheral_last_eq {A : Type} [Group A] {n : ℕ}
    (δ : Fin (n + 1) → A) (hp : (List.ofFn δ).reverse.prod = 1) :
    δ (Fin.last n) = (List.ofFn (fun j : Fin n => δ j.castSucc)).reverse.prod⁻¹ := by
  rw [List.ofFn_succ_last, List.reverse_append, List.reverse_singleton,
    List.prod_append, List.prod_singleton] at hp
  exact eq_inv_of_mul_eq_one_left hp

/-- Deleting the final generator gives the unrestricted universal property. -/
theorem peripheral_without_last_universal {A : Type} [Group A] {n : ℕ}
    (δ : Fin (n + 1) → A) (hp : (List.ofFn δ).reverse.prod = 1)
    (hu : ∀ (H : Type) [Group H] (v : Fin (n + 1) → H),
      (List.ofFn v).reverse.prod = 1 →
      ∃! φ : A →* H, ∀ j, φ (δ j) = v j)
    (H : Type) [Group H] (v : Fin n → H) :
    ∃! φ : A →* H, ∀ j, φ (δ j.castSucc) = v j := by
  let w : Fin (n + 1) → H := Fin.lastCases (List.ofFn v).reverse.prod⁻¹ v
  have hw : (List.ofFn w).reverse.prod = 1 := by
    rw [List.ofFn_succ_last, List.reverse_append, List.reverse_singleton,
      List.prod_append, List.prod_singleton]
    simp only [w, Fin.lastCases_castSucc, Fin.lastCases_last, inv_mul_cancel]
  obtain ⟨f, hf, huniq⟩ := hu H w hw
  refine ⟨f, ?_, ?_⟩
  · intro j
    simpa only [w, Fin.lastCases_castSucc] using hf j.castSucc
  intro g hg
  apply huniq
  intro j
  induction j using Fin.lastCases with
  | last =>
      rw [peripheral_last_eq δ hp, map_inv, map_list_prod, List.map_reverse,
        List.map_ofFn]
      simp only [Function.comp_def, hg, w, Fin.lastCases_last]
  | cast j => simpa only [w, Fin.lastCases_castSucc] using hg j

/-- The first n named generators are an actual free basis, with their indices retained.
Source: the universal property of the free group, Mathlib `FreeGroup.lift`. -/
theorem peripheral_free_basis_equiv {A : Type} [Group A] {n : ℕ}
    (δ : Fin (n + 1) → A) (hp : (List.ofFn δ).reverse.prod = 1)
    (hu : ∀ (H : Type) [Group H] (v : Fin (n + 1) → H),
      (List.ofFn v).reverse.prod = 1 →
      ∃! φ : A →* H, ∀ j, φ (δ j) = v j) :
    ∃ e : A ≃* FreeGroup (Fin n), ∀ j, e (δ j.castSucc) = FreeGroup.of j := by
  obtain ⟨f, hf, _⟩ := peripheral_without_last_universal δ hp hu _ FreeGroup.of
  let g : FreeGroup (Fin n) →* A := FreeGroup.lift (fun j => δ j.castSucc)
  have hgf : g.comp f = MonoidHom.id A := by
    obtain ⟨_, _, huniq⟩ := peripheral_without_last_universal δ hp hu A
      (fun j => δ j.castSucc)
    apply (huniq _ ?_).trans (huniq _ ?_).symm
    · intro j
      change g (f (δ j.castSucc)) = δ j.castSucc
      rw [hf]
      exact FreeGroup.lift_apply_of
    · intro j; rfl
  have hfg : f.comp g = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro j
    change f (g (FreeGroup.of j)) = FreeGroup.of j
    rw [FreeGroup.lift_apply_of]
    exact hf j
  exact ⟨{ toFun := f
           invFun := g
           left_inv := fun x => DFunLike.congr_fun hgf x
           right_inv := fun x => DFunLike.congr_fun hfg x
           map_mul' := f.map_mul }, hf⟩

end HodgeLean.Foundations.Program.G34Native
