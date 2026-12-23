module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveDegreeSectionComparison
public import HodgeLean.Foundations.Library.Hilbert.FlatProjectiveTwist
public import HodgeLean.Foundations.Library.Hilbert.GrassmannianDegreeQuotient
public import HodgeLean.Foundations.Library.Hilbert.RelativeGrassmannianQuotient
public import HodgeLean.Foundations.Library.Hilbert.RelativeHilbertKernelRecovery

/-! # Proofs for the Grassmannian point of a fixed Hilbert family

Implication from the high-twist base change, kernel generation and the degree-section
comparison to the Grassmannian point of a flat fixed-polynomial family in `ℙⁿ` over an
affine locally Noetherian base, and its injectivity.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

/-- The section quotient of a Grassmannian point is its own pullback along the identity of the
base: the adapter from the conclusion of `fixedHilbert_grassmannianPoint` to the degree premise of
`grassmannianLocusTwistQuotient_baseChange` at `f = 𝟙`.
Source: EGA I (Springer 1971), §9.7.4–9.7.5, the universal quotient pulled back along a
composite of base maps (`f5sheaf_pb_comp`), at the identity. -/
theorem grassmannianLocusSectionQuotient_quotIso_pb_id {n d k : ℕ} {T : Over (Spec ↧ℂ)}
    (g : T ⟶ projectiveDegreeGrassmannian n d k) :
    f5sheaf_QuotIso (grassmannianLocusSectionQuotient g)
      (f5sheaf_pb (𝟙 T : T ⟶ T).left (grassmannianLocusSectionQuotient g)) := by
  have h := f5sheaf_pb_comp (𝟙 T.left)
    (g.left ≫ pullback.snd f5_complexStructure (f5_grassmannian k (projectiveDegreeRank n d)).hom)
    (f5sheaf_univπ k (projectiveDegreeRank n d))
  rw [Category.id_comp] at h
  exact h

theorem fixedHilbert_grassmannianPoint_aux (n : ℕ) (P : Polynomial ℚ) :
    ∃ D : ℕ, ∀ (T : Over (Spec ↧ℂ)) [IsAffine T.left] [IsLocallyNoetherian T.left]
      (J : (Product (degreeProjectiveSpace n) T).IdealSheafData),
      IsFixedHilbertFamily (degreeProjectiveSpace n) T (projectiveDegreeTwist n) P J →
      ∀ d ≥ D,
        let p := pullback.snd (degreeProjectiveSpace n).hom T.hom
        let q := hilbertTwistRestriction J (projectiveDegreeTwist n d)
        ∃! g : T ⟶ projectiveDegreeGrassmannian n d ⌊P.eval (d : ℚ)⌋₊,
          f5sheaf_QuotIso (grassmannianLocusSectionQuotient g)
            (projectiveDegreeSectionComparison n d T ≫ (Scheme.Modules.pushforward p).map q) := by
  obtain ⟨D, hD⟩ := flatProjectiveTwist_baseChange n P
  refine ⟨D, fun T _ _ J hJ d hd => ?_⟩
  intro p q
  obtain ⟨hepi, hfree, -⟩ := hD T J hJ d hd
  have hiso := projectiveDegreeSectionComparison_isIso n d T
  have hc : Epi (projectiveDegreeSectionComparison n d T) :=
    @IsIso.epi_of_iso _ _ _ _ (projectiveDegreeSectionComparison n d T) hiso
  let k := ⌊P.eval (d : ℚ)⌋₊
  let N := projectiveDegreeRank n d
  let s := pullback.snd f5_complexStructure (f5_grassmannian k N).hom
  obtain ⟨g, hg, hunique⟩ :=
    (relativeGrassmannianUniversalQuotient k N (Spec ↧ℂ) f5_complexStructure).2.2 T _
      (projectiveDegreeSectionComparison n d T ≫ (Scheme.Modules.pushforward p).map q)
      (@epi_comp _ _ _ _ _ _ hc _ hepi) hfree
  refine ⟨g, (f5sheaf_pb_comp g.left s (f5sheaf_univπ k N)).trans hg, ?_⟩
  intro g' hg'
  exact hunique g' ((f5sheaf_pb_comp g'.left s (f5sheaf_univπ k N)).symm.trans hg')

theorem fixedHilbert_grassmannianPoint_injective_aux (n : ℕ) (P : Polynomial ℚ) :
    ∃ D : ℕ, ∀ (T : Over (Spec ↧ℂ)) [IsAffine T.left] [IsLocallyNoetherian T.left]
      (J J' : (Product (degreeProjectiveSpace n) T).IdealSheafData),
      IsFixedHilbertFamily (degreeProjectiveSpace n) T (projectiveDegreeTwist n) P J →
      IsFixedHilbertFamily (degreeProjectiveSpace n) T (projectiveDegreeTwist n) P J' →
      ∀ d ≥ D, ∀ (k : ℕ) (g : T ⟶ projectiveDegreeGrassmannian n d k),
        let p := pullback.snd (degreeProjectiveSpace n).hom T.hom
        f5sheaf_QuotIso (grassmannianLocusSectionQuotient g)
            (projectiveDegreeSectionComparison n d T ≫ (Scheme.Modules.pushforward p).map
              (hilbertTwistRestriction J (projectiveDegreeTwist n d))) →
          f5sheaf_QuotIso (grassmannianLocusSectionQuotient g)
            (projectiveDegreeSectionComparison n d T ≫ (Scheme.Modules.pushforward p).map
              (hilbertTwistRestriction J' (projectiveDegreeTwist n d))) →
          J = J' := by
  obtain ⟨D, hD⟩ := flatProjectiveTwist_kernelGenerated n P
  refine ⟨D, fun T _ _ J J' hJ hJ' d hd k g => ?_⟩
  intro p hg hg'
  have hiso := projectiveDegreeSectionComparison_isIso n d T
  have hid := grassmannianLocusSectionQuotient_quotIso_pb_id g
  have hline := GrassmannianDegreeQuotientProofs.productDegreeTwist_line n d T
  have e₁ := ideal_eq_of_lineRestriction_quotIso _ _ _ hline
    (grassmannianLocusTwistQuotient_baseChange g (𝟙 T) J hiso (hD T J hJ d hd).1
      (hid.symm.trans hg))
  have e₂ := ideal_eq_of_lineRestriction_quotIso _ _ _ hline
    (grassmannianLocusTwistQuotient_baseChange g (𝟙 T) J' hiso (hD T J' hJ' d hd).1
      (hid.symm.trans hg'))
  exact e₁.symm.trans e₂

end HodgeLean.Foundations.Library.Hilbert
