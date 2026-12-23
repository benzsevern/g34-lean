module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveEmbeddedDescentProofs

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

/-! # Affine finite-stage input for embedded flat descent.
-/

/-- Construct a finitely presented embedded model over a finite-type affine complex base.
Source: Stacks Project (2026), Lemmas 32.10.1(1–2) (01ZM) and 32.8.5 (01ZP), checked against source. -/
theorem projectiveFlattening_exists_finiteType_embeddedModel (n : ℕ)
    (T : Over (Spec ↧ℂ)) [IsAffine T.left]
    (J : (Product (degreeProjectiveSpace n) T).IdealSheafData) :
    let p := J.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom T.hom
    LocallyOfFinitePresentation p → QuasiCompact p → QuasiSeparated p →
    ∃ (S : Over (Spec ↧ℂ)) (_ : IsAffine S.left) (_ : IsLocallyNoetherian S.left)
      (g : T ⟶ S) (I : (Product (degreeProjectiveSpace n) S).IdealSheafData),
      LocallyOfFiniteType S.hom ∧
        LocallyOfFinitePresentation (I.subschemeι ≫ pullback.snd
          (degreeProjectiveSpace n).hom S.hom) ∧
        I.comap (productMap (degreeProjectiveSpace n) g) = J :=
  ProjectiveEmbeddedDescentProofs.projectiveFlattening_exists_finiteType_embeddedModel_aux n T J

#print axioms projectiveFlattening_exists_finiteType_embeddedModel

/-- Enlarge the coefficient stage of an embedded model to retain flatness.
Source: Stacks Project (2026), Lemma 32.8.7 (04AI), checked against source. -/
theorem projectiveFlattening_exists_flat_refinement (n : ℕ)
    {S T : Over (Spec ↧ℂ)} [IsAffine S.left] [IsLocallyNoetherian S.left]
    [IsAffine T.left] (g : T ⟶ S)
    (I : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (hfp : LocallyOfFinitePresentation (I.subschemeι ≫ pullback.snd
      (degreeProjectiveSpace n).hom S.hom))
    (hflat : Flat ((I.comap (productMap (degreeProjectiveSpace n) g)).subschemeι ≫
      pullback.snd (degreeProjectiveSpace n).hom T.hom)) :
    ∃ (S' : Over (Spec ↧ℂ)) (_ : IsAffine S'.left) (_ : IsLocallyNoetherian S'.left)
      (f : T ⟶ S') (h : S' ⟶ S),
      f ≫ h = g ∧ LocallyOfFiniteType h.left ∧
        Flat ((I.comap (productMap (degreeProjectiveSpace n) h)).subschemeι ≫
          pullback.snd (degreeProjectiveSpace n).hom S'.hom) :=
  ProjectiveEmbeddedDescentProofs.projectiveFlattening_exists_flat_refinement_aux n g I hfp hflat

#print axioms projectiveFlattening_exists_flat_refinement

end HodgeLean.Foundations.Library.Hilbert
