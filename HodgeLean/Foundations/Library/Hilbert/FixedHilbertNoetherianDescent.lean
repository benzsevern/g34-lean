module

public import HodgeLean.Foundations.Library.Hilbert.FixedHilbertNoetherianDescentProofs

/-! # Noetherian descent for fixed Hilbert families of projective space

For the projective ambient with twists `𝒪(d)`, this supplies the fixed-polynomial stage and
the descent of equality of pulled-back ideals needed for affine test schemes.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

/-- Over a locally Noetherian base the geometric fibre polynomial of a flat projective family is
locally constant, so an affine test scheme over which the polynomial is `P` factors through an
affine open and closed stratum over which the family is a fixed Hilbert family. Source: Hartshorne,
Algebraic Geometry (GTM 52, 1977), Ch. III, Thm. 9.9 (a flat closed subscheme of `ℙⁿ_T` over a
Noetherian base has locally constant Hilbert polynomial), with Nitsure, Construction of Hilbert and
Quot schemes, in FGA Explained (AMS, 2005), ch.5 §5.1; citation not checked against the text. -/
theorem projectiveHilbert_exists_polynomialStratum (N : ℕ) (P : Polynomial ℚ)
    {S T : Over (Spec ↧ℂ)} [IsAffine S.left] [IsLocallyNoetherian S.left] [IsAffine T.left]
    (f : T ⟶ S) (I : (Product (degreeProjectiveSpace N) S).IdealSheafData)
    (hflat : Flat (I.subschemeι ≫ pullback.snd (degreeProjectiveSpace N).hom S.hom))
    (hfp : LocallyOfFinitePresentation
      (I.subschemeι ≫ pullback.snd (degreeProjectiveSpace N).hom S.hom))
    (hT : HasGeometricHilbertPolynomial (degreeProjectiveSpace N) T (projectiveDegreeTwist N) P
      (I.comap (productMap (degreeProjectiveSpace N) f))) :
    ∃ (S' : Over (Spec ↧ℂ)) (_ : IsAffine S'.left) (_ : IsLocallyNoetherian S'.left)
      (f' : T ⟶ S') (h : S' ⟶ S), f' ≫ h = f ∧
        IsFixedHilbertFamily (degreeProjectiveSpace N) S' (projectiveDegreeTwist N) P
          (I.comap (productMap (degreeProjectiveSpace N) h)) :=
  FixedHilbertNoetherianDescentProofs.projectiveHilbert_exists_polynomialStratum_aux N P f I
    hflat hfp hT

/-- Two maps from an affine scheme to a scheme locally of finite type over `ℂ` that pull a fixed
Hilbert family back to the same ideal already agree on that pullback at an affine locally Noetherian
stage through which both factor. Source: Grothendieck, EGA IV₃ (Publ. IHÉS 28, 1966), Thm. 8.8.2
(maps of a limit into a scheme locally of finite presentation factor through a stage) and Thm. 8.5.2
(quasi-coherent ideals of finite presentation agreeing on the limit agree at a stage); citation not
checked against the text. -/
theorem projectiveHilbert_hom_eq_descends (N : ℕ) (P : Polynomial ℚ)
    (H : Over (Spec ↧ℂ)) [LocallyOfFiniteType H.hom]
    (Z : (fixedHilbertPresheaf (degreeProjectiveSpace N) (projectiveDegreeTwist N) P).obj
      (Opposite.op H))
    {T : Over (Spec ↧ℂ)} [IsAffine T.left] (g₁ g₂ : T ⟶ H)
    (h : Z.val.comap (productMap (degreeProjectiveSpace N) g₁) =
      Z.val.comap (productMap (degreeProjectiveSpace N) g₂)) :
    ∃ (S : Over (Spec ↧ℂ)) (_ : IsAffine S.left) (_ : IsLocallyNoetherian S.left)
      (f : T ⟶ S) (g₁' g₂' : S ⟶ H), f ≫ g₁' = g₁ ∧ f ≫ g₂' = g₂ ∧
        Z.val.comap (productMap (degreeProjectiveSpace N) g₁') =
          Z.val.comap (productMap (degreeProjectiveSpace N) g₂') :=
  FixedHilbertNoetherianDescentProofs.projectiveHilbert_hom_eq_descends_aux N P H Z g₁ g₂ h

#print axioms projectiveHilbert_exists_polynomialStratum
#print axioms projectiveHilbert_hom_eq_descends

end HodgeLean.Foundations.Library.Hilbert
