module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatPolynomialLocusProofs

/-! # The fixed fibre-polynomial locus of a flat projective family

The statement identifies maps whose pullbacks have the specified geometric
fibre polynomial.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

/-- The affine open and closed locus of a prescribed geometric-fibre polynomial.
Source: Nitsure, Construction of Hilbert and Quot Schemes (2005), arXiv:math/0504590v1, §2 and §3 Theorem 3.7(2), checked against source. -/
theorem projectiveFlattening_flatPolynomialLocus (n : ℕ) (P : Polynomial ℚ)
    (S : Over (Spec ↧ℂ)) [IsAffine S.left] [IsLocallyNoetherian S.left]
    (I : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (hflat : Flat (I.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom S.hom)) :
    ∃ U : S.left.Opens, IsAffine U.toScheme ∧ IsClosed (U : Set S.left) ∧
      ∀ (V : Over (Spec ↧ℂ)) (f : V ⟶ S),
        HasGeometricHilbertPolynomial (degreeProjectiveSpace n) V (projectiveDegreeTwist n) P
          (I.comap (productMap (degreeProjectiveSpace n) f)) ↔ Set.range f.left ⊆ (U : Set S.left) :=
  ProjectiveFlatPolynomialLocusProofs.projectiveFlattening_flatPolynomialLocus_aux n P S I hflat

#print axioms projectiveFlattening_flatPolynomialLocus

end HodgeLean.Foundations.Library.Hilbert
