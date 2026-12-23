module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import HodgeLean.Ported.Hironaka.Algebra.Smooth.StandardSmoothLift
import HodgeLean.Ported.Hironaka.Scheme.Smooth.SmoothAmbientLift
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.CategoryTheory.MorphismProperty.Descent

/-! Affine opens of thickenings in an affine ambient scheme. -/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeLean.Foundations.Library.Families.AbelianDeformAtlasAffine

universe u

open Algebra.StandardSmoothLift

private theorem exists_affine_etale_lift {W X Y : Scheme.{u}}
    [IsAffine W] [IsAffine X] [IsAffine Y]
    (f : W ⟶ X) [Etale f] (i : X ⟶ Y) [IsClosedImmersion i] :
    ∃ (T : Scheme.{u}) (_ : IsAffine T) (g : T ⟶ Y) (_ : Etale g) (j : W ⟶ T),
      IsPullback j f g i := by
  let R := Γ(Y, ⊤)
  let S := Γ(X, ⊤)
  let B := Γ(W, ⊤)
  letI : Algebra R S := i.appTop.hom.toAlgebra
  letI : Algebra S B := f.appTop.hom.toAlgebra
  letI : Algebra R B := (i.appTop ≫ f.appTop).hom.toAlgebra
  letI : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hi : Function.Surjective (algebraMap R S) := i.app_surjective ⊤ (isAffineOpen_top Y)
  have hf : Algebra.Etale S B := by
    apply RingHom.etale_algebraMap.mp
    change f.appTop.hom.Etale
    have htop : f.appLE (⊤ : X.Opens) (⊤ : W.Opens) le_top = f.appTop :=
      f.appLE_eq_app (U := ⊤)
    rw [← htop]
    exact f.etale_appLE (isAffineOpen_top X) (isAffineOpen_top W) le_top
  letI := Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.mp hf
  obtain ⟨ι, σ, hσ, hι, P, hd⟩ :=
    Algebra.IsStandardSmoothOfRelativeDimension.out (n := 0) (R := S) (S := B)
  letI := hσ
  letI := hι
  let α := Spec.map (CommRingCat.ofHom (algebraMap R (Ambient hi P)))
  let β := Spec.map (CommRingCat.ofHom (ambientToS hi P))
  have h₁ := (isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_liftedQuot hi P)).flip
  have hfactor : Spec.map (CommRingCat.ofHom (liftedToS hi P).toRingHom) =
      β ≫ Spec.map (CommRingCat.ofHom (algebraMap (LiftedQuot hi P) (Ambient hi P))) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ambientToS_comp_algebraMap]
  haveI : IsOpenImmersion
      (Spec.map (CommRingCat.ofHom (algebraMap (LiftedQuot hi P) (Ambient hi P)))) :=
    IsOpenImmersion.of_isLocalization (liftedJac hi P)
  rw [hfactor] at h₁
  have h₂ := h₁.of_comp_mono_fst
  have hcomp : Spec.map (CommRingCat.ofHom (algebraMap (LiftedQuot hi P) (Ambient hi P))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (LiftedQuot hi P))) = α := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  rw [hcomp] at h₂
  haveI : Etale α := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    (RingHom.etale_algebraMap.mpr (Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero.mpr
      (hd ▸ isStandardSmoothOfRelativeDimension_ambient hi P)))
  refine ⟨_, inferInstance, α ≫ Y.isoSpec.inv, inferInstance, W.toSpecΓ ≫ β, ?_⟩
  refine h₂.of_iso W.isoSpec.symm (Iso.refl _) X.isoSpec.symm Y.isoSpec.symm ?_ ?_ ?_ ?_
  · change β ≫ 𝟙 _ = W.isoSpec.inv ≫ W.isoSpec.hom ≫ β
    rw [Category.comp_id, Iso.inv_hom_id_assoc]
  · exact Scheme.isoSpec_inv_naturality f
  · rw [Iso.refl_hom, Category.id_comp, Iso.symm_hom]
  · exact Scheme.isoSpec_inv_naturality i

private theorem isOpenImmersion_of_etale_of_surjective_base_change
    {W T X Y : Scheme.{u}} {j : W ⟶ T} {f : W ⟶ X} {g : T ⟶ Y} {i : X ⟶ Y}
    [Etale g] [Surjective i] [IsOpenImmersion f] (sq : IsPullback j f g i) :
    IsOpenImmersion g := by
  have hdesc : MorphismProperty.DescendsAlong (@Surjective : MorphismProperty Scheme.{u})
      @Surjective := by
    constructor
    intro _ _ _ _ fst snd f₀ g₀ h hk hp
    letI : Surjective f₀ := hk
    letI : Surjective fst := hp
    haveI : Surjective (snd ≫ g₀) := h.w ▸ (inferInstance : Surjective (fst ≫ f₀))
    exact Surjective.of_comp snd g₀
  letI : MorphismProperty.DescendsAlong
      (MorphismProperty.diagonal (@Surjective : MorphismProperty Scheme.{u})) @Surjective :=
    @MorphismProperty.instDescendsAlongDiagonalOfRespectsIsoOfIsStableUnderBaseChange
      Scheme.{u} inferInstance inferInstance @Surjective @Surjective
      hdesc inferInstance inferInstance
  have hd : MorphismProperty.diagonal (@Surjective : MorphismProperty Scheme.{u}) f :=
    inferInstanceAs (Surjective (pullback.diagonal f))
  haveI : Surjective (pullback.diagonal g) :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := MorphismProperty.diagonal @Surjective)
      (Q := @Surjective) sq.flip inferInstance hd
  haveI : IsIso (pullback.diagonal g) :=
    (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, inferInstance⟩
  haveI : Mono g := (pullback.isIso_diagonal_iff g).mp inferInstance
  exact IsOpenImmersion.of_flat_of_mono g

/-- An affine open lifts to an affine open across a thickening in an affine ambient scheme.
Source: Stacks Project, Lemma 37.2.3 (Tag 06AD, checked against source). -/
theorem isAffineOpen_of_surjective_closedImmersion {X Y : Scheme.{u}} [IsAffine Y]
    (i : X ⟶ Y) [IsClosedImmersion i] [Surjective i] {V : Y.Opens}
    (hV : IsAffineOpen (i ⁻¹ᵁ V)) : IsAffineOpen V := by
  haveI : IsAffine X := isAffine_of_isAffineHom i
  let U := i ⁻¹ᵁ V
  haveI : IsAffine (U : Scheme.{u}) := hV
  obtain ⟨T, hT, g, hg, j, sq⟩ := exists_affine_etale_lift U.ι i
  haveI : IsOpenImmersion g := isOpenImmersion_of_etale_of_surjective_base_change sq
  have hr : i ⁻¹ᵁ g.opensRange = U := by
    ext x
    change i x ∈ Set.range g ↔ x ∈ U
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨p, _, hp⟩ := Scheme.exists_preimage_of_isPullback sq t x ht
      exact hp ▸ p.property
    · intro hx
      let p : U := ⟨x, hx⟩
      exact ⟨j p, congrArg (fun k : (U : Scheme.{u}) ⟶ Y => k p) sq.w⟩
  have heq : g.opensRange = V := by
    ext y
    obtain ⟨x, rfl⟩ := i.surjective y
    exact Iff.of_eq (congrArg (fun O : X.Opens => x ∈ O) hr)
  rw [← heq, ← g.image_top_eq_opensRange]
  exact g.isAffineOpen_iff_of_isOpenImmersion.mpr (isAffineOpen_top T)

#print axioms exists_affine_etale_lift
#print axioms isOpenImmersion_of_etale_of_surjective_base_change
#print axioms isAffineOpen_of_surjective_closedImmersion

end HodgeLean.Foundations.Library.Families.AbelianDeformAtlasAffine
