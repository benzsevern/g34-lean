module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.FixedHilbertGrassmannianPointProofs

/-! # The Grassmannian point of a flat fixed-polynomial family in `ℙⁿ`

For a polynomial `P` there is a degree bound `D` such that, for every affine locally
Noetherian `T` over `ℂ` and every flat fixed-polynomial family `J` in `ℙⁿ × T`, and every
`d ≥ D`, the degree-`d` restriction quotient of `J` (the free degree-`d` forms, through
`projectiveDegreeSectionComparison`, onto the relative sections of `𝒪(d)` on the
subscheme) is the pullback of the universal quotient along exactly one map
`g : T ⟶ projectiveDegreeGrassmannian n d ⌊P(d)⌋₊`, and two families with the same point are
equal.

Convention: `f5_grassmannianOver k N` classifies quotients of rank `k` of the free sheaf of
rank `N` (`relativeGrassmannianUniversalQuotient`), so `Gr(N_d − P(d), N_d)`
(kernel dimension first) is written here with the quotient rank `⌊P(d)⌋₊`.

Scope: implication from `flatProjectiveTwist_baseChange`, `flatProjectiveTwist_kernelGenerated`,
`relativeGrassmannianUniversalQuotient`, `grassmannianLocusTwistQuotient_baseChange`,
`ideal_eq_of_lineRestriction_quotIso` and `projectiveDegreeSectionComparison_isIso`. Test
schemes are affine and locally Noetherian (the range of the two high-twist inputs); the
extension to all test schemes and the locus of points in the Grassmannian are later units.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

/-- In high degree a flat fixed-polynomial family in `ℙⁿ` over an affine locally Noetherian
base has exactly one Grassmannian point whose pulled-back universal quotient is its degree
quotient.
Source: Nitsure, Construction of Hilbert and Quot Schemes, arXiv:math/0504590v1 (2005), §5,
diagram (**) and the morphism to the Grassmannian of `H⁰(𝒪(r))` built from it;
EGA I (Springer 1971), §9.7.4–9.7.5, for the universal property of the Grassmannian. -/
theorem fixedHilbert_grassmannianPoint (n : ℕ) (P : Polynomial ℚ) :
    ∃ D : ℕ, ∀ (T : Over (Spec ↧ℂ)) [IsAffine T.left] [IsLocallyNoetherian T.left]
      (J : (Product (degreeProjectiveSpace n) T).IdealSheafData),
      IsFixedHilbertFamily (degreeProjectiveSpace n) T (projectiveDegreeTwist n) P J →
      ∀ d ≥ D,
        let p := pullback.snd (degreeProjectiveSpace n).hom T.hom
        let q := hilbertTwistRestriction J (projectiveDegreeTwist n d)
        ∃! g : T ⟶ projectiveDegreeGrassmannian n d ⌊P.eval (d : ℚ)⌋₊,
          f5sheaf_QuotIso (grassmannianLocusSectionQuotient g)
            (projectiveDegreeSectionComparison n d T ≫ (Scheme.Modules.pushforward p).map q) :=
  fixedHilbert_grassmannianPoint_aux n P

/-- In high degree two flat fixed-polynomial families in `ℙⁿ` over the same affine locally
Noetherian base whose degree quotients are pulled back along the same Grassmannian map are
equal.
Source: Nitsure, Construction of Hilbert and Quot Schemes, arXiv:math/0504590v1 (2005), §5,
diagram (**) and the reconstruction of the ideal from its degree-`r` quotient that follows
it. -/
theorem fixedHilbert_grassmannianPoint_injective (n : ℕ) (P : Polynomial ℚ) :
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
          J = J' :=
  fixedHilbert_grassmannianPoint_injective_aux n P

example (n : ℕ) (P : Polynomial ℚ) :
    ∃ D : ℕ, ∀ (T : Over (Spec ↧ℂ)) [IsAffine T.left] [IsLocallyNoetherian T.left]
      (J : (Product (degreeProjectiveSpace n) T).IdealSheafData),
      IsFixedHilbertFamily (degreeProjectiveSpace n) T (projectiveDegreeTwist n) P J →
      ∀ d ≥ D, ∃ g : T ⟶ projectiveDegreeGrassmannian n d ⌊P.eval (d : ℚ)⌋₊,
        f5sheaf_QuotIso (grassmannianLocusSectionQuotient g)
          (projectiveDegreeSectionComparison n d T ≫
            (Scheme.Modules.pushforward (pullback.snd (degreeProjectiveSpace n).hom T.hom)).map
              (hilbertTwistRestriction J (projectiveDegreeTwist n d))) := by
  obtain ⟨D, hD⟩ := fixedHilbert_grassmannianPoint n P
  exact ⟨D, fun T _ _ J hJ d hd => (hD T J hJ d hd).exists⟩

#print axioms fixedHilbert_grassmannianPoint
#print axioms fixedHilbert_grassmannianPoint_injective

end HodgeLean.Foundations.Library.Hilbert
