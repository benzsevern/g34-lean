module

public import HodgeLean.Foundations.Library.Curves.Picard.Families.Defs

@[expose] public section

/-! # Parameter maps and ideal pullbacks

These identities retain the literal parameter morphisms and ideal sheaves.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace HodgeLean.Foundations.Curves.Picard.Families

theorem productMap_id (C T : Over (Spec ↧ℂ)) :
    productMap C (𝟙 T) = 𝟙 (Product C T) := by
  apply pullback.hom_ext <;> simp [productMap]

theorem productMap_comp (C : Over (Spec ↧ℂ))
    {T₁ T₂ T₃ : Over (Spec ↧ℂ)} (f : T₁ ⟶ T₂) (g : T₂ ⟶ T₃) :
    productMap C (f ≫ g) = productMap C f ≫ productMap C g := by
  apply pullback.hom_ext <;> simp [productMap]

theorem productMap_isPullback (C : Over (Spec ↧ℂ))
    {T T' : Over (Spec ↧ℂ)} (f : T' ⟶ T) :
    IsPullback (productMap C f) (pullback.snd C.hom T'.hom)
      (pullback.snd C.hom T.hom) f.left := by
  apply IsPullback.of_right (h₁₂ := pullback.fst C.hom T.hom)
    (h₂₂ := T.hom) (v₁₃ := C.hom) ?_ (by simp [productMap])
    (IsPullback.of_hasPullback C.hom T.hom)
  simpa [productMap] using IsPullback.of_hasPullback C.hom T'.hom

theorem ideal_pullback_id (C T : Over (Spec ↧ℂ))
    (I : (Product C T).IdealSheafData) :
    I.comap (productMap C (𝟙 T)) = I := by
  rw [productMap_id, Scheme.IdealSheafData.comap_id]

theorem ideal_pullback_comp (C : Over (Spec ↧ℂ))
    {T₁ T₂ T₃ : Over (Spec ↧ℂ)} (f : T₁ ⟶ T₂) (g : T₂ ⟶ T₃)
    (I : (Product C T₃).IdealSheafData) :
    I.comap (productMap C (f ≫ g)) =
      (I.comap (productMap C g)).comap (productMap C f) := by
  rw [productMap_comp, Scheme.IdealSheafData.comap_comp]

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

theorem classifying_map_unique {C : Over (Spec ↧ℂ)} {n : ℕ}
    (A : ParameterSpace C n)
    (hA : ∀ (T : Over (Spec ↧ℂ)) (D : Family C T n),
      ∃! f : T ⟶ A.base, A.universal.ideal.comap (productMap C f) = D.ideal)
    {T : Over (Spec ↧ℂ)} (D : Family C T n) (f g : T ⟶ A.base)
    (hf : A.universal.ideal.comap (productMap C f) = D.ideal)
    (hg : A.universal.ideal.comap (productMap C g) = D.ideal) : f = g := by
  obtain ⟨u, _, hu⟩ := hA T D
  exact (hu f hf).trans (hu g hg).symm

theorem universal_preserving_endomorphism {C : Over (Spec ↧ℂ)} {n : ℕ}
    (A : ParameterSpace C n)
    (hA : ∀ (T : Over (Spec ↧ℂ)) (D : Family C T n),
      ∃! f : T ⟶ A.base, A.universal.ideal.comap (productMap C f) = D.ideal)
    (f : A.base ⟶ A.base)
    (hf : A.universal.ideal.comap (productMap C f) = A.universal.ideal) :
    f = 𝟙 A.base :=
  classifying_map_unique A hA A.universal f (𝟙 A.base) hf
    (ideal_pullback_id C A.base A.universal.ideal)

theorem representing_models_iso {C : Over (Spec ↧ℂ)} {n : ℕ}
    (A B : ParameterSpace C n)
    (hA : ∀ (T : Over (Spec ↧ℂ)) (D : Family C T n),
      ∃! f : T ⟶ A.base, A.universal.ideal.comap (productMap C f) = D.ideal)
    (hB : ∀ (T : Over (Spec ↧ℂ)) (D : Family C T n),
      ∃! f : T ⟶ B.base, B.universal.ideal.comap (productMap C f) = D.ideal) :
    ∃ e : A.base ≅ B.base,
      B.universal.ideal.comap (productMap C e.hom) = A.universal.ideal ∧
      A.universal.ideal.comap (productMap C e.inv) = B.universal.ideal := by
  obtain ⟨f, hf, _⟩ := hB A.base A.universal
  obtain ⟨g, hg, _⟩ := hA B.base B.universal
  have hfg : f ≫ g = 𝟙 A.base := by
    apply universal_preserving_endomorphism A hA
    rw [ideal_pullback_comp, hg, hf]
  have hgf : g ≫ f = 𝟙 B.base := by
    apply universal_preserving_endomorphism B hB
    rw [ideal_pullback_comp, hf, hg]
  exact ⟨⟨f, g, hfg, hgf⟩, hf, hg⟩

end HodgeLean.Foundations.Curves.Picard.Families
