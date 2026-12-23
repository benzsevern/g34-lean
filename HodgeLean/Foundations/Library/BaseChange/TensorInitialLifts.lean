module

public import HodgeLean.Foundations.Library.BaseChange.TensorConeLifts

@[expose] public section

noncomputable section
open scoped TensorProduct
namespace HodgeLean.Foundations.Library.BaseChange
universe u

/-- The canonical initial cone identification retains its unique lifting property
under scalar extension when the canonical cone-kernel comparison is bijective.
Source: Hartshorne, Algebraic Geometry, III.12.1, universal comparison maps. -/
theorem tensor_initial_comparison_lifts
    {R A P₀ P₁ P₂ C₀ C₁ : Type u}
    [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup P₀] [AddCommGroup P₁] [AddCommGroup P₂]
    [AddCommGroup C₀] [AddCommGroup C₁]
    [Module R P₀] [Module R P₁] [Module R P₂]
    [Module R C₀] [Module R C₁]
    (e₀ : P₀ →ₗ[R] P₁) (e₁ : P₁ →ₗ[R] P₂)
    (δ₀ : C₀ →ₗ[R] C₁)
    (v₀ : P₀ →ₗ[R] C₀) (v₁ : P₁ →ₗ[R] C₁)
    (he : e₁.comp e₀ = 0) (hv : δ₀.comp v₀ = v₁.comp e₀)
    (hinit : ∀ (u : C₀) (p : P₁), δ₀ u = v₁ p → e₁ p = 0 →
      ∃! x : P₀, v₀ x = u ∧ e₀ x = p)
    (hker :
      let b := (δ₀.coprod (-v₁)).prod
        (-(e₁.comp (LinearMap.snd R C₀ P₁)))
      Function.Bijective (TwoChartCech.kerBaseChangeHom b A)) :
    ∀ (u : TensorProduct R A C₀) (p : TensorProduct R A P₁),
      δ₀.baseChange A u = v₁.baseChange A p → e₁.baseChange A p = 0 →
      ∃! x : TensorProduct R A P₀,
        v₀.baseChange A x = u ∧ e₀.baseChange A x = p := by
  let b := (δ₀.coprod (-v₁)).prod
    (-(e₁.comp (LinearMap.snd R C₀ P₁)))
  let f : P₀ →ₗ[R] LinearMap.ker b := (v₀.prod e₀).codRestrict _ (by
    intro x
    change (δ₀ (v₀ x) + -v₁ (e₀ x), -e₁ (e₀ x)) = 0
    have h₁ := LinearMap.congr_fun hv x
    have h₂ := LinearMap.congr_fun he x
    change δ₀ (v₀ x) = v₁ (e₀ x) at h₁
    change e₁ (e₀ x) = 0 at h₂
    rw [h₁, h₂, add_neg_cancel, neg_zero]
    rfl)
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      have h := congrArg Subtype.val hxy
      exact (hinit (v₀ y) (e₀ y)
        (LinearMap.congr_fun hv y) (LinearMap.congr_fun he y)).unique
          ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩ ⟨rfl, rfl⟩
    · intro z
      have hz := z.property
      change (δ₀ z.val.1 + -v₁ z.val.2, -e₁ z.val.2) = 0 at hz
      have hz₁ : δ₀ z.val.1 = v₁ z.val.2 :=
        eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg, Prod.fst_zero] using congrArg Prod.fst hz)
      have hz₂ : e₁ z.val.2 = 0 := neg_eq_zero.mp (congrArg Prod.snd hz)
      obtain ⟨x, hx, _⟩ := hinit z.val.1 z.val.2 hz₁ hz₂
      exact ⟨x, Subtype.ext (Prod.ext hx.1 hx.2)⟩
  let E := (LinearEquiv.ofBijective f hf).baseChange R A
  let T := TensorProduct.prodRight R A A C₀ P₁
  let j := (T.toLinearMap.comp (LinearMap.ker (b.baseChange A)).subtype).comp
    ((TwoChartCech.kerBaseChangeHom b A).comp E.toLinearMap)
  have hj (x : A ⊗[R] P₀) :
      j x = (v₀.baseChange A x, e₀.baseChange A x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero]; rfl
    | tmul a x => rfl
    | add x y hx hy =>
      simp only [map_add, hx, hy, Prod.mk_add_mk]
  have hb (z : A ⊗[R] (C₀ × P₁)) :
      (TensorProduct.prodRight R A A C₁ P₂) (b.baseChange A z) =
        (δ₀.baseChange A (T z).1 - v₁.baseChange A (T z).2,
          -e₁.baseChange A (T z).2) := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero, Prod.fst_zero, Prod.snd_zero, sub_zero, neg_zero]; rfl
    | tmul a z =>
      change (a ⊗ₜ[R] (δ₀ z.1 + -v₁ z.2), a ⊗ₜ[R] (-e₁ z.2)) = _
      simp only [TensorProduct.tmul_add, TensorProduct.tmul_neg]
      rfl
    | add x y hx hy =>
      simp only [map_add, hx, hy, Prod.fst_add, Prod.snd_add]
      apply Prod.ext <;> dsimp only [Prod.fst_add, Prod.snd_add] <;> abel
  intro u p hu hp
  let z := T.symm (u, p)
  have hz : z ∈ LinearMap.ker (b.baseChange A) := by
    change b.baseChange A z = 0
    apply (TensorProduct.prodRight R A A C₁ P₂).injective
    rw [hb]
    simp only [z, LinearEquiv.apply_symm_apply]
    change (δ₀.baseChange A u - v₁.baseChange A p, -e₁.baseChange A p) = _
    rw [hu, sub_self, hp, neg_zero, map_zero]
    rfl
  obtain ⟨w, hw⟩ := hker.surjective ⟨z, hz⟩
  obtain ⟨x, hx⟩ := E.surjective w
  have hji : Function.Injective j :=
    T.injective.comp ((LinearMap.ker (b.baseChange A)).subtype_injective.comp
      (hker.injective.comp E.injective))
  have hjx : j x = (u, p) := by
    change T (((TwoChartCech.kerBaseChangeHom b A) (E x)).val) = (u, p)
    rw [hx, hw]
    exact T.apply_symm_apply (u, p)
  refine ⟨x, ?_, ?_⟩
  · rw [hj] at hjx
    exact ⟨congrArg Prod.fst hjx, congrArg Prod.snd hjx⟩
  · intro y hy
    apply hji
    rw [hj, hy.1, hy.2, hjx]

#print axioms tensor_initial_comparison_lifts
end HodgeLean.Foundations.Library.BaseChange
