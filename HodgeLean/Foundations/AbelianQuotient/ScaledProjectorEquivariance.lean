module
-- shake: keep-all

public import HodgeLean.Foundations.AbelianQuotient.ScaledProjector
public import HodgeLean.Foundations.AbelianQuotient.Injectivity
public import HodgeLean.Foundations.AbelianQuotient.IntegralInverse

/-!
# Equivariance of the complementary image of a scaled projector

For an endomorphism `f` of an abelian variety and a scale `N`, the image of the complementary
numerator `[N] - f` has a rational `H¹` restriction kernel equal to the kernel of
`N - f^*`. Any linear operator commuting with `f^*` preserves it, and so descends through
the pullback of any quotient by that image. Claimed: these three facts, for every
endomorphism and scale.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open HodgeLean.Adapters HodgeLean.RealDefs HodgeLean.Foundations
open scoped CategoryTheory.MonObj

namespace HodgeLean.Foundations.AbelianQuotient

namespace ScaledProjectorEquivariance

/-- The canonical image factor followed by the image inclusion is the endomorphism. Source: Mathlib
`Scheme.Hom.toImage_imageι`; Mumford, *Abelian Varieties*, §8, citation not checked against the
text. -/
theorem factor_comp {A : Variety} (f : Hom A A) :
    (projectorImageFactor f).hom ≫ (imageSubvariety f).inclusion.hom = f.hom := by
  apply Over.OverMorphism.ext
  exact Scheme.Hom.toImage_imageι f.hom.left

/-- The canonical image factor is onto on complex points.
Source: `canonical_image_abelian`. -/
theorem factor_surjective {A : Variety} (f : Hom A A) :
    Function.Surjective (Point.map (projectorImageFactor f).hom) :=
  (Classical.choose_spec (canonical_image_abelian f)).2.2.2.2.2.2

end ScaledProjectorEquivariance

/-- The complementary numerator pulls back to the scale minus the projector on rational H¹. Source:
Birkenhake–Lange, *Complex Abelian Varieties*, 2nd ed., §1.2 (the rational representation is
additive), citation not checked against the text; `spec_homPullback_mul`, `spec_homPullback_zpow`.
-/
theorem projectorDifference_pullback {A : Variety} (f : Hom A A) (N : ℕ) :
    homPullback (projectorDifference f N).hom 1 =
      (N : ℚ) • LinearMap.id - homPullback f.hom 1 := by
  change homPullback ((multiplication A N).hom / f.hom) 1 = _
  rw [div_eq_mul_inv, spec_homPullback_mul, multiplication_nat_hom, ← zpow_neg_one,
    spec_homPullback_zpow, spec_homPullback_zpow, spec_homPullback_id]
  simp only [Int.cast_natCast, Int.cast_neg, Int.cast_one, neg_one_smul, sub_eq_add_neg]

/-- The restriction kernel of the canonical image equals the kernel of the endomorphism.
Source: `injective_pullback_of_surjective` and `spec_homPullback_comp`. -/
theorem ker_imageSubvariety_inclusion_pullback {A : Variety} (f : Hom A A) :
    LinearMap.ker (homPullback (imageSubvariety f).inclusion.hom 1) =
      LinearMap.ker (homPullback f.hom 1) := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker, ← ScaledProjectorEquivariance.factor_comp f,
    spec_homPullback_comp, LinearMap.comp_apply]
  constructor
  · intro h
    rw [h, map_zero]
  · intro h
    exact injective_pullback_of_surjective (projectorImageFactor f)
      (ScaledProjectorEquivariance.factor_surjective f) (h.trans (map_zero _).symm)

set_option maxRecDepth 4000 in
/-- An operator commuting with the projector on rational H¹ preserves the restriction kernel
of the complementary image.
Source: G34 v1.5, §4.2, Proposition 4.6, Step 2 (`U` commutes with `ℚ[G]` and preserves
each `e′H¹`), checked against source; `projectorDifference_pullback`. -/
theorem projectorDifference_kernel_stable {A : Variety} (f : Hom A A) (N : ℕ)
    (L : Module.End ℚ (HQ A.X 1))
    (hL : L ∘ₗ homPullback f.hom 1 = homPullback f.hom 1 ∘ₗ L)
    {x : HQ A.X 1}
    (hx : x ∈ LinearMap.ker
      (homPullback (imageSubvariety (projectorDifference f N)).inclusion.hom 1)) :
    L x ∈ LinearMap.ker
      (homPullback (imageSubvariety (projectorDifference f N)).inclusion.hom 1) := by
  have hker := ker_imageSubvariety_inclusion_pullback (projectorDifference f N)
  rw [hker, LinearMap.mem_ker] at hx ⊢
  rw [projectorDifference_pullback, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply] at hx ⊢
  have hfx : homPullback f.hom 1 x = (N : ℚ) • x := (sub_eq_zero.mp hx).symm
  have hcomm : L (homPullback f.hom 1 x) = homPullback f.hom 1 (L x) :=
    LinearMap.congr_fun hL x
  rw [← hcomm, hfx, map_smul, sub_self]

/-- Descend a linear operator through an injective linear map whose range it preserves.
Source: Mathlib `LinearEquiv.ofInjective` and `LinearMap.codRestrict`. -/
def descendedAction {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W]
    [Module ℚ W] (p : W →ₗ[ℚ] V) (hp : Function.Injective p) (L : V →ₗ[ℚ] V)
    (hL : ∀ w, L (p w) ∈ LinearMap.range p) : W →ₗ[ℚ] W :=
  (LinearEquiv.ofInjective p hp).symm.toLinearMap ∘ₗ (L ∘ₗ p).codRestrict _ hL

/-- The descended operator intertwines the original one through the injective map.
Source: `descendedAction`. -/
theorem descendedAction_spec {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W]
    [Module ℚ W] (p : W →ₗ[ℚ] V) (hp : Function.Injective p) (L : V →ₗ[ℚ] V)
    (hL : ∀ w, L (p w) ∈ LinearMap.range p) :
    L ∘ₗ p = p ∘ₗ descendedAction p hp L hL := by
  ext w
  change L (p w) = p ((LinearEquiv.ofInjective p hp).symm ⟨L (p w), hL w⟩)
  have h := LinearEquiv.ofInjective_apply p (h := hp)
    ((LinearEquiv.ofInjective p hp).symm ⟨L (p w), hL w⟩)
  rw [LinearEquiv.apply_symm_apply] at h
  exact h

/-- The descended operator is the only one intertwining through the injective map.
Source: `descendedAction_spec`. -/
theorem descendedAction_unique {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W]
    [Module ℚ W] (p : W →ₗ[ℚ] V) (hp : Function.Injective p) (L : V →ₗ[ℚ] V)
    (hL : ∀ w, L (p w) ∈ LinearMap.range p) (M : W →ₗ[ℚ] W) (hM : L ∘ₗ p = p ∘ₗ M) :
    M = descendedAction p hp L hL := by
  ext w
  apply hp
  have h1 := LinearMap.congr_fun hM w
  have h2 := LinearMap.congr_fun (descendedAction_spec p hp L hL) w
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h1 h2
  rw [← h1, h2]

set_option maxRecDepth 4000 in
/-- Through a quotient whose rational H¹ pullback is injective with range the restriction
kernel of the complementary image, every operator commuting with the projector descends.
Source: G34 v1.5, §4.2, Proposition 4.6, Step 2 (`U` preserves each `H¹(Y′) = e′H¹(J(C))`),
checked against source; `projectorDifference_kernel_stable`, `descendedAction_spec`. -/
theorem projectorDifference_quotient_descends {A : Variety} (f : Hom A A) (N : ℕ)
    (q : Projection (imageSubvariety (projectorDifference f N)))
    (hinj : Function.Injective (homPullback q.map.hom 1))
    (hrange : LinearMap.range (homPullback q.map.hom 1) =
      LinearMap.ker (homPullback (imageSubvariety (projectorDifference f N)).inclusion.hom 1))
    (L : Module.End ℚ (HQ A.X 1))
    (hL : L ∘ₗ homPullback f.hom 1 = homPullback f.hom 1 ∘ₗ L) :
    ∃! M : Module.End ℚ (HQ q.Q.X 1),
      L ∘ₗ homPullback q.map.hom 1 = homPullback q.map.hom 1 ∘ₗ M := by
  have hstable : ∀ w, L (homPullback q.map.hom 1 w) ∈
      LinearMap.range (homPullback q.map.hom 1) := by
    intro w
    rw [hrange]
    apply projectorDifference_kernel_stable f N L hL
    rw [← hrange]
    exact ⟨w, rfl⟩
  exact ⟨descendedAction _ hinj L hstable, descendedAction_spec _ hinj L hstable,
    fun M hM => descendedAction_unique _ hinj L hstable M hM⟩

#print axioms projectorDifference_pullback
#print axioms ker_imageSubvariety_inclusion_pullback
#print axioms projectorDifference_kernel_stable
#print axioms descendedAction_spec
#print axioms descendedAction_unique
#print axioms projectorDifference_quotient_descends

end HodgeLean.Foundations.AbelianQuotient
