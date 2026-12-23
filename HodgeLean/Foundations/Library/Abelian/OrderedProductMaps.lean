module

public import HodgeLean.Foundations.Program.CycleFoundationsFinite
public import HodgeLean.Foundations.Program.LefschetzPowerInvariantsDefs

@[expose] public section

/-! # Factorwise maps between ordered products and powers -/

noncomputable section

open scoped CategoryTheory.MonObj
open CategoryTheory AlgebraicGeometry MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open HodgeLean.Adapters

namespace HodgeLean.Foundations.Program

/-- The map `∏_j F_j ⟶ J^r` with components `ι_j`, factor by factor on the iterated products.
Source: G32 v0.16, proof of Proposition 4.6, paragraph "Γ is algebraic" (the inclusions
`X' ↪ J(C)`, giving `ι₀`); Mathlib `MonoidalCategory.tensorHom`. -/
def g32c_lift (J : Over (Spec ↧ℂ)) :
    ∀ (r : ℕ) (F : Fin r → Over (Spec ↧ℂ)), (∀ i, F i ⟶ J) → (cfd_product r F ⟶ g3_power J r)
  | 0, _, _ => 𝟙 _
  | r + 1, F, f => f 0 ⊗ₘ g32c_lift J r (fun i => F i.succ) (fun i => f i.succ)

example (J : Over (Spec ↧ℂ)) (F : Fin 0 → Over (Spec ↧ℂ)) (f : ∀ i, F i ⟶ J) :
    g32c_lift J 0 F f = 𝟙 _ := rfl

/-- The map `J^r ⟶ ∏_j F_j` with components `p_j`, factor by factor on the iterated products.
Source: G32 v0.16, proof of Proposition 4.6, paragraph "Γ is algebraic" (the homomorphisms
`N₀ e_{X'} : J(C) → X'`, giving `π`); Mathlib `MonoidalCategory.tensorHom`. -/
def g32c_lower (J : Over (Spec ↧ℂ)) :
    ∀ (r : ℕ) (F : Fin r → Over (Spec ↧ℂ)), (∀ i, J ⟶ F i) → (g3_power J r ⟶ cfd_product r F)
  | 0, _, _ => 𝟙 _
  | r + 1, F, p => p 0 ⊗ₘ g32c_lower J r (fun i => F i.succ) (fun i => p i.succ)

example (J : Over (Spec ↧ℂ)) (F : Fin 1 → Over (Spec ↧ℂ)) (p : ∀ i, J ⟶ F i) :
    g32c_lower J 1 F p = p 0 ⊗ₘ 𝟙 _ := rfl

theorem g32c_comp_pow_retract {P J : Over (Spec ↧ℂ)} [MonObj P] (f : P ⟶ J) (p : J ⟶ P)
    {N N₀ : ℕ} (hfp : f ≫ p = 𝟙 P ^ N) (hN : N ∣ N₀) : f ≫ p ≫ 𝟙 P ^ (N₀ / N) = 𝟙 P ^ N₀ := by
  rw [← Category.assoc, hfp, MonObj.comp_pow, Category.comp_id, ← pow_mul, Nat.mul_div_cancel' hN]

theorem g32c_tensor_one_pow {A B : Over (Spec ↧ℂ)} [MonObj A] [MonObj B] (n : ℕ) :
    (𝟙 A ^ n) ⊗ₘ (𝟙 B ^ n) = 𝟙 (A ⊗ B) ^ n := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [tensorHom_fst, MonObj.pow_comp, MonObj.comp_pow, Category.id_comp, Category.comp_id]
  · rw [tensorHom_snd, MonObj.pow_comp, MonObj.comp_pow, Category.id_comp, Category.comp_id]

section
variable (J : Over (Spec ↧ℂ))

theorem g32c_lower_proj : ∀ (r : ℕ) (F : Fin r → Over (Spec ↧ℂ)) (p : ∀ i, J ⟶ F i) (i : Fin r),
    g32c_lower J r F p ≫ cfd_proj r F i = g3_proj J r i ≫ p i
  | 0, _, _, i => i.elim0
  | r + 1, F, p, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact tensorHom_fst _ _
    · change (p 0 ⊗ₘ g32c_lower J r (fun i => F i.succ) (fun i => p i.succ)) ≫
          snd (F 0) (cfd_product r fun k => F k.succ) ≫ cfd_proj r (fun k => F k.succ) j =
            (snd _ _ ≫ g3_proj J r j) ≫ _
      rw [tensorHom_snd_assoc, g32c_lower_proj r _ _ j, Category.assoc]

variable [GrpObj J]

theorem g32c_lift_isMonHom : ∀ (r : ℕ) (F : Fin r → Over (Spec ↧ℂ)) [∀ i, GrpObj (F i)]
    (f : ∀ i, F i ⟶ J), (∀ i, IsMonHom (f i)) → IsMonHom (g32c_lift J r F f)
  | 0, _, _, _, _ => inferInstanceAs (IsMonHom (𝟙 (𝟙_ (Over (Spec ↧ℂ)))))
  | r + 1, F, _, f, hf => by
    have := g32c_lift_isMonHom r (fun i => F i.succ) (fun i => f i.succ) fun i => hf i.succ
    have := hf 0
    exact inferInstanceAs
      (IsMonHom (f 0 ⊗ₘ g32c_lift J r (fun i => F i.succ) (fun i => f i.succ)))

omit [GrpObj J] in
theorem g32c_lift_lower : ∀ (r : ℕ) (F : Fin r → Over (Spec ↧ℂ)) [∀ i, GrpObj (F i)]
    (f : ∀ i, F i ⟶ J) (p : ∀ i, J ⟶ F i) (N : ℕ), (∀ i, f i ≫ p i = 𝟙 (F i) ^ N) →
    g32c_lift J r F f ≫ g32c_lower J r F p = 𝟙 (cfd_product r F) ^ N
  | 0, _, _, _, _, _, _ => SemiCartesianMonoidalCategory.toUnit_unique _ _
  | r + 1, F, _, f, p, N, h => by
    change (f 0 ⊗ₘ g32c_lift J r (fun i => F i.succ) (fun i => f i.succ)) ≫
      (p 0 ⊗ₘ g32c_lower J r (fun i => F i.succ) (fun i => p i.succ)) = _
    rw [tensorHom_comp_tensorHom, h 0,
      g32c_lift_lower r (fun i => F i.succ) _ _ N fun i => h i.succ]
    exact g32c_tensor_one_pow N

end

#print axioms g32c_comp_pow_retract
#print axioms g32c_lower_proj
#print axioms g32c_lift_isMonHom
#print axioms g32c_lift_lower

end HodgeLean.Foundations.Program
