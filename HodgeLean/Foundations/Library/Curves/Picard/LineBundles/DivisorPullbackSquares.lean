module

public import HodgeLean.Foundations.Library.Curves.Picard.Families.Defs

@[expose] public section

/-! # Parameter maps and ideal pullbacks

These identities retain the literal parameter morphisms and ideal sheaves.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.LineBundles
open Families

theorem productMap_isPullback (C : Over (Spec ↧ℂ))
    {T T' : Over (Spec ↧ℂ)} (f : T' ⟶ T) :
    IsPullback (productMap C f) (pullback.snd C.hom T'.hom)
      (pullback.snd C.hom T.hom) f.left := by
  apply IsPullback.of_right (h₁₂ := pullback.fst C.hom T.hom)
    (h₂₂ := T.hom) (v₁₃ := C.hom) ?_ (by simp [productMap])
    (IsPullback.of_hasPullback C.hom T.hom)
  simpa [productMap] using IsPullback.of_hasPullback C.hom T'.hom

theorem ideal_parameter_square (C : Over (Spec ↧ℂ))
    {T T' : Over (Spec ↧ℂ)} (f : T' ⟶ T)
    (I : (Product C T).IdealSheafData) :
    IsPullback
      ((I.comapIso (productMap C f)).hom ≫ pullback.snd _ _)
      ((I.comap (productMap C f)).subschemeι ≫ pullback.snd C.hom T'.hom)
      (I.subschemeι ≫ pullback.snd C.hom T.hom) f.left := by
  have h : IsPullback (I.comapIso (productMap C f)).hom
      (I.comap (productMap C f)).subschemeι
      (pullback.fst (productMap C f) I.subschemeι) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  have h' := h.paste_horiz (IsPullback.of_hasPullback (productMap C f) I.subschemeι).flip
  have h'' : IsPullback
      ((I.comapIso (productMap C f)).hom ≫ pullback.snd _ _)
      (I.comap (productMap C f)).subschemeι I.subschemeι (productMap C f) := by
    simpa only [Category.id_comp] using h'
  exact h''.paste_vert (productMap_isPullback C f)

theorem family_pullback_finite_flat (C : Over (Spec ↧ℂ))
    {T T' : Over (Spec ↧ℂ)} {n : ℕ} (D : Family C T n) (f : T' ⟶ T) :
    IsFinite ((D.ideal.comap (productMap C f)).subschemeι ≫
      pullback.snd C.hom T'.hom) ∧
    Flat ((D.ideal.comap (productMap C f)).subschemeι ≫
      pullback.snd C.hom T'.hom) := by
  exact ⟨MorphismProperty.of_isPullback (P := @IsFinite)
      (ideal_parameter_square C f D.ideal) D.finite,
    MorphismProperty.of_isPullback (P := @Flat)
      (ideal_parameter_square C f D.ideal) D.flat⟩

end HodgeLean.Foundations.Curves.Picard.LineBundles
