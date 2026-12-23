module

public import HodgeLean.Foundations.Program.G34Native.MarkedRelativeHilbertSpacesDefs
import HodgeLean.Foundations.Library.Analytic.AnalytificationChowProjective
import HodgeLean.Foundations.Library.Hilbert.HilbertClosedEmbedding
import HodgeLean.Foundations.Library.Hilbert.HilbertContainmentLocus
import HodgeLean.Foundations.Library.Hilbert.RelativeHilbertUniversalPullback

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Program.G34Native (IsRelativeHilbertFamily RelativeHilbertRepresentative)

namespace HodgeLean.Foundations.Library.Hilbert.RelativeHilbertClosedEmbedding

private theorem containment_iff_kernel {S A X : Scheme.{0}} (p : A ⟶ S)
    [IsProjective p] (f : X ⟶ S) (e : X ⟶ A) [IsClosedImmersion e] (he : e ≫ p = f)
    {twist : ℕ → A.Modules} {P : Polynomial ℚ}
    (R : RelativeHilbertRepresentative p twist P) [IsLocallyNoetherian R.space.left]
    {T : Over S} (g : T ⟶ R.space) :
    let L := hilbertContainmentLocus p e R.space.hom R.universal R.flatFamily.1
    let a := pullback.map p T.hom p R.space.hom (𝟙 A) g.left (𝟙 S)
      (by simp) (by simp only [Category.comp_id, Over.w])
    (∃ v : T.left ⟶ L.subscheme, v ≫ L.subschemeι = g.left) ↔
      (closedEmbeddingBaseChange f p e he T.hom).ker ≤ R.universal.comap a := by
  intro L a
  let Z := R.universal
  let J := Z.comap a
  let u := (Z.comapIso a).hom ≫ pullback.snd a Z.subschemeι
  have ha : IsPullback a (pullback.snd p T.hom) (pullback.snd p R.space.hom) g.left := by
    apply IsPullback.of_right (h₁₂ := pullback.fst p R.space.hom)
      (h₂₂ := R.space.hom) (v₁₃ := p) ?_ (by simp [a])
      (IsPullback.of_hasPullback p R.space.hom)
    simpa [a] using IsPullback.of_hasPullback p T.hom
  have hJ : IsPullback u J.subschemeι Z.subschemeι a := by
    have h : IsPullback (Z.comapIso a).hom J.subschemeι
        (pullback.fst a Z.subschemeι) (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by simp [J]⟩
    simpa only [Category.id_comp] using
      h.paste_horiz (IsPullback.of_hasPullback a Z.subschemeι).flip
  let ψ := (hJ.paste_vert ha).isoPullback
  have hu : ψ.hom ≫ pullback.fst (Z.subschemeι ≫ pullback.snd p R.space.hom) g.left = u :=
    (hJ.paste_vert ha).isoPullback_hom_fst
  have hproj : u ≫ Z.subschemeι ≫ pullback.fst p R.space.hom =
      J.subschemeι ≫ pullback.fst p T.hom := by
    rw [hJ.w_assoc]
    simp [a]
  let b := closedEmbeddingBaseChange f p e he T.hom
  haveI : IsClosedImmersion b :=
    HilbertClosedEmbeddingProofs.closedEmbeddingBaseChange_isClosedImmersion f p e he T.hom
  have hb := HilbertClosedEmbeddingProofs.closedEmbeddingBaseChange_isPullback f p e he T.hom
  change (∃ v : T.left ⟶ L.subscheme, v ≫ L.subschemeι = g.left) ↔ b.ker ≤ J
  rw [hilbertContainmentLocus_factor_iff p e R.space.hom Z R.flatFamily.1 g.left,
    ← J.ker_subschemeι, ← HilbertContainmentLocusProofs.factor_iff_ker_le b J.subschemeι]
  constructor
  · rintro ⟨c, hc⟩
    let c' := ψ.hom ≫ c
    have hcomm : J.subschemeι ≫ pullback.fst p T.hom = c' ≫ e := by
      rw [show c' ≫ e = ψ.hom ≫ c ≫ e by simp only [c', Category.assoc], hc,
        ← Category.assoc, hu, hproj]
    exact ⟨hb.lift J.subschemeι c' hcomm, hb.lift_fst _ _ _⟩
  · rintro ⟨c, hc⟩
    refine ⟨ψ.inv ≫ c ≫ pullback.fst f T.hom, ?_⟩
    calc
      (ψ.inv ≫ c ≫ pullback.fst f T.hom) ≫ e =
          ψ.inv ≫ c ≫ b ≫ pullback.fst p T.hom := by
        simp only [b, Category.assoc, HilbertClosedEmbeddingProofs.closedEmbeddingBaseChange_fst]
      _ = ψ.inv ≫ J.subschemeι ≫ pullback.fst p T.hom := by rw [← Category.assoc c, hc]
      _ = pullback.fst (Z.subschemeι ≫ pullback.snd p R.space.hom) g.left ≫ Z.subschemeι ≫
            pullback.fst p R.space.hom := by
        rw [← hproj, ← hu]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- Restrict a projective relative Hilbert representative to the containment locus of a
closed immersion. The universal ideal is pulled back to the locus and transported by the
natural closed-immersion correspondence.
Source: G34 v1.5, Lemma 6.1, first paragraph of the proof (checked against source). -/
theorem restrict_to_closedEmbedding {S A X : Scheme.{0}} [IsLocallyNoetherian S]
    (p : A ⟶ S) [IsProjective p] (f : X ⟶ S) (e : X ⟶ A) [IsClosedImmersion e]
    (he : e ≫ p = f) (twistX : ℕ → X.Modules) (twistA : ℕ → A.Modules)
    (htwist : ∀ d, Nonempty (twistX d ≅ (Scheme.Modules.pullback e).obj (twistA d)))
    (P : Polynomial ℚ) (R : RelativeHilbertRepresentative p twistA P) :
    Nonempty (RelativeHilbertRepresentative f twistX P) := by
  letI : IsProjective R.space.hom := R.projective
  letI : IsLocallyNoetherian R.space.left := LocallyOfFiniteType.isLocallyNoetherian R.space.hom
  let L := hilbertContainmentLocus p e R.space.hom R.universal R.flatFamily.1
  let V := Over.mk (L.subschemeι ≫ R.space.hom)
  let v₀ : V ⟶ R.space := Over.homMk L.subschemeι rfl
  let a (T : Over S) (g : T ⟶ R.space) := pullback.map p T.hom p R.space.hom
    (𝟙 A) g.left (𝟙 S) (by simp) (by simp only [Category.comp_id, Over.w])
  let J (T : Over S) (g : T ⟶ R.space) := R.universal.comap (a T g)
  let b (T : Over S) := closedEmbeddingBaseChange f p e he T.hom
  have hk : (b V).ker ≤ J V v₀ :=
    (containment_iff_kernel p f e he R v₀).mp ⟨𝟙 _, Category.id_comp _⟩
  obtain ⟨E, hE, -, hnat⟩ := idealSheafData_closedImmersion_equiv f p e he V.hom
  let U := E.symm ⟨J V v₀, hk⟩
  have hU : U.map (b V) = J V v₀ :=
    (hE U).symm.trans (congrArg Subtype.val (E.apply_symm_apply ⟨_, hk⟩))
  have hFamily (T : Over S) (I : (pullback f T.hom).IdealSheafData) :=
    isRelativeHilbertFamily_closedImmersion_iff f p e he T.hom twistX twistA htwist P I
  have flatU : IsRelativeHilbertFamily f V.hom twistX P U :=
    by
    apply (hFamily V U).mpr
    rw [hU]
    exact R.isRelativeHilbertFamily_universal_comap v₀
  let c (T : Over S) (v : T ⟶ V) := pullback.map f T.hom f V.hom (𝟙 X) v.left (𝟙 S)
    (by simp) (by simp only [Category.comp_id, Over.w])
  have hrestrict (T : Over S) (v : T ⟶ V) : (U.comap (c T v)).map (b T) = J T (v ≫ v₀) := by
    rw [show (U.comap (c T v)).map (b T) = (U.map (b V)).comap
        (pullback.map p T.hom p V.hom (𝟙 A) v.left (𝟙 S)
          (by simp) (by simp only [Category.comp_id, Over.w])) from hnat T.hom v.left (Over.w v) U,
      hU]
    unfold J
    rw [← Scheme.IdealSheafData.comap_comp]
    congr 1
    apply pullback.hom_ext <;> simp [a, Category.assoc]
  refine ⟨{ space := V
            projective := HodgeLean.Foundations.Analytic.AnalytificationChow_isProjective_comp_of_isClosedImmersion
              L.subschemeι R.space.hom
            universal := U
            flatFamily := flatU
            represents := fun T ↦ ⟨?_, ?_⟩ }⟩
  · intro v w hvw
    change U.comap (c T v) = U.comap (c T w) at hvw
    have h : J T (v ≫ v₀) = J T (w ≫ v₀) :=
      (hrestrict T v).symm.trans ((congrArg (fun I ↦ I.map (b T)) hvw).trans (hrestrict T w))
    have h' : v ≫ v₀ = w ≫ v₀ := (R.represents T).1 h
    apply Over.OverMorphism.ext
    apply (cancel_mono L.subschemeι).mp
    exact congrArg (fun g : T ⟶ R.space ↦ g.left) h'
  · intro I
    change IsRelativeHilbertFamily f T.hom twistX P I ↔ ∃ v, U.comap (c T v) = I
    constructor
    · intro hI
      obtain ⟨g, hg⟩ := ((R.represents T).2 (I.map (b T))).mp ((hFamily T I).mp hI)
      have hg' : J T g = I.map (b T) := hg
      have hkT : (b T).ker ≤ J T g := hg'.symm ▸ HilbertClosedEmbeddingProofs.ker_le_map (b T) I
      obtain ⟨v, hv⟩ := (containment_iff_kernel p f e he R g).mpr hkT
      let v' : T ⟶ V := Over.homMk v (by
        change v ≫ (L.subschemeι ≫ R.space.hom) = T.hom
        rw [← Category.assoc, hv, Over.w])
      have heq : v' ≫ v₀ = g := Over.OverMorphism.ext hv
      have hmap : (U.comap (c T v')).map (b T) = I.map (b T) :=
        (hrestrict T v').trans (heq.symm ▸ hg')
      obtain ⟨F, hF, -, -⟩ := idealSheafData_closedImmersion_equiv f p e he T.hom
      exact ⟨v', F.injective (Subtype.ext ((hF _).trans (hmap.trans (hF _).symm)))⟩
    · rintro ⟨v, rfl⟩
      apply (hFamily T _).mpr
      rw [hrestrict T v]
      exact R.isRelativeHilbertFamily_universal_comap (v ≫ v₀)

#print axioms restrict_to_closedEmbedding

end HodgeLean.Foundations.Library.Hilbert.RelativeHilbertClosedEmbedding
