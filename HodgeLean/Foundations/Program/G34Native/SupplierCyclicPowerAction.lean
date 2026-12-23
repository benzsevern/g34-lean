module

public import HodgeLean.Foundations.Program.SchoenCoordinateActionLaws

@[expose] public section

noncomputable section
set_option maxHeartbeats 200000
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs
open scoped BigOperators
namespace HodgeLean.Foundations.Program

/-- Coordinate action on the same curve power for an arbitrary cyclic residual group.
Source: Schoen (1988), §1, p. 5 and §2, p. 12; G34 §4.1.
Example: for power zero this is the unique morphism to the terminal object. -/
def supplier_coordinateAction {A : Type} [Group A] {m : ℕ} (Y : Over (Spec ↧ℂ))
    (a : A → (Y ⟶ Y)) (e : A ≃* Multiplicative (ZMod m))
    (h : ℕ) (v : Fin h → ZMod m) (σ : Equiv.Perm (Fin h)) :
    g3_power Y h ⟶ g3_power Y h :=
  s2_lift h (fun i => g3_proj Y h (σ.symm i) ≫ a (e.symm (.ofAdd (v i))))

/-- Identity and composition for the arbitrary cyclic coordinate action.
Source: Schoen (1988), §2, coordinate action on the product. -/
theorem supplier_coordinateAction_laws {A : Type} [Group A] {m : ℕ} (Y : Over (Spec ↧ℂ))
    (a : A → (Y ⟶ Y))
    (e : A ≃* Multiplicative (ZMod m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u) (h : ℕ) :
    supplier_coordinateAction Y a e h 0 1 = 𝟙 (g3_power Y h) ∧
    ∀ (v w : Fin h → ZMod m) (σ τ : Equiv.Perm (Fin h)),
      supplier_coordinateAction Y a e h v σ ≫ supplier_coordinateAction Y a e h w τ =
        supplier_coordinateAction Y a e h (fun i => w i + v (τ.symm i)) (τ * σ) := by
  constructor
  · apply s2_product_hom_ext h
    intro i
    simp only [supplier_coordinateAction, s2_check_lift_proj, Equiv.Perm.one_apply,
      Equiv.Perm.one_symm, Pi.zero_apply, ofAdd_zero, map_one,
      ha1, Category.comp_id, Category.id_comp]
  · intro v w σ τ
    apply s2_product_hom_ext h
    intro i
    simp only [supplier_coordinateAction, Category.assoc, s2_check_lift_proj]
    rw [← Category.assoc, s2_check_lift_proj, Category.assoc, ← hamul]
    congr 1
    exact congrArg a (map_mul e.symm _ _).symm


/-- Every retained coordinate action has its explicit inverse as an actual scheme-product automorphism.
Source: Schoen (1988), §2, p. 12; finite zero-sum translations and permutations. -/
def supplier_coordinateActionIso {A : Type} [Group A] {m : ℕ} (Y : Over (Spec ↧ℂ))
    (a : A → (Y ⟶ Y))
    (e : A ≃* Multiplicative (ZMod m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u)
    (h : ℕ) (v : Fin h → ZMod m) (σ : Equiv.Perm (Fin h)) :
    g3_power Y h ≅ g3_power Y h where
  hom := supplier_coordinateAction Y a e h v σ
  inv := supplier_coordinateAction Y a e h (fun i => -v (σ i)) σ⁻¹
  hom_inv_id := by
    rw [(supplier_coordinateAction_laws Y a e ha1 hamul h).2]
    have hz : (fun i => -v (σ i) + v ((σ⁻¹).symm i)) = 0 := by
      funext i
      simp only [Equiv.Perm.inv_def, Equiv.symm_symm, neg_add_cancel, Pi.zero_apply]
    rw [hz, inv_mul_cancel]
    exact (supplier_coordinateAction_laws Y a e ha1 hamul h).1
  inv_hom_id := by
    rw [(supplier_coordinateAction_laws Y a e ha1 hamul h).2]
    have hz : (fun i => v i + -v (σ (σ.symm i))) = 0 := by
      funext i
      simp only [Equiv.apply_symm_apply, add_neg_cancel, Pi.zero_apply]
    rw [hz, mul_inv_cancel]
    exact (supplier_coordinateAction_laws Y a e ha1 hamul h).1


/-- The actual subgroup of product automorphisms given by zero-sum translations and permutations.
Source: Schoen (1988), §2, p. 12; finite zero-sum translations and permutations. -/
def supplier_sumZeroActionGroup {A : Type} [Group A] {m : ℕ} (Y : Over (Spec ↧ℂ))
    (a : A → (Y ⟶ Y))
    (e : A ≃* Multiplicative (ZMod m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u) (h : ℕ) :
    Subgroup (Aut (g3_power Y h)) where
  carrier := {f | ∃ (v : Fin h → ZMod m) (σ : Equiv.Perm (Fin h)),
    ∑ i, v i = 0 ∧ f.asIso.hom = supplier_coordinateAction Y a e h v σ}
  one_mem' := ⟨0, 1, by simp only [Pi.zero_apply, Finset.sum_const_zero],
    (supplier_coordinateAction_laws Y a e ha1 hamul h).1.symm⟩
  mul_mem' := by
    rintro f g ⟨v, σ, hv, hf⟩ ⟨w, τ, hw, hg⟩
    refine ⟨(fun i => v i + w (σ.symm i)), σ * τ, ?_, ?_⟩
    · rw [Finset.sum_add_distrib, Equiv.sum_comp, hv, hw, add_zero]
    · change g.asIso.hom ≫ f.asIso.hom = _
      rw [hg, hf, (supplier_coordinateAction_laws Y a e ha1 hamul h).2]
  inv_mem' := by
    rintro f ⟨v, σ, hv, hf⟩
    refine ⟨(fun i => -v (σ i)), σ⁻¹, ?_, ?_⟩
    · rw [Finset.sum_neg_distrib, Equiv.sum_comp, hv, neg_zero]
    · have heq : f = Aut.of (supplier_coordinateActionIso Y a e ha1 hamul h v σ) := by
        apply Aut.ext
        apply Iso.ext
        exact hf
      subst f
      rfl


/-- The actual zero-sum product action subgroup is finite, including nonfaithful actions.
Source: Schoen (1988), §2, p. 12; finite zero-sum translations and permutations. -/
theorem supplier_sumZeroActionGroup_finite {A : Type} [Group A] {m : ℕ} [NeZero m] (Y : Over (Spec ↧ℂ))
    (a : A → (Y ⟶ Y))
    (e : A ≃* Multiplicative (ZMod m))
    (ha1 : a 1 = 𝟙 Y) (hamul : ∀ u v, a (u * v) = a v ≫ a u) (h : ℕ) :
    Finite (supplier_sumZeroActionGroup Y a e ha1 hamul h) := by
  let A : ((Fin h → ZMod m) × Equiv.Perm (Fin h)) →
      (g3_power Y h ⟶ g3_power Y h) := fun p => supplier_coordinateAction Y a e h p.1 p.2
  letI : Finite (Set.range A) := (Set.finite_range A).to_subtype
  let F : supplier_sumZeroActionGroup Y a e ha1 hamul h → Set.range A := fun g =>
    ⟨g.val.asIso.hom, by
      obtain ⟨v, σ, _, hg⟩ := g.property
      exact ⟨(v, σ), hg.symm⟩⟩
  apply Finite.of_injective F
  intro f g hfg
  apply Subtype.ext
  apply Aut.ext
  apply Iso.ext
  exact congrArg Subtype.val hfg


#print axioms supplier_coordinateAction
#print axioms supplier_coordinateAction_laws
#print axioms supplier_coordinateActionIso
#print axioms supplier_sumZeroActionGroup
#print axioms supplier_sumZeroActionGroup_finite
end HodgeLean.Foundations.Program
