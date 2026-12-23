module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFibrePolynomialProofs

/-! # The Hilbert-polynomial locus in flat projective families

For every embedded family in standard projective space over a locally
Noetherian complex base, flatness implies local constancy of its fibre
Hilbert polynomial and clopenness of each polynomial locus. Geometric-point
membership is an implication in both directions from the field-extension
comparison.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

/-- The fibre Hilbert polynomial varies locally constantly on the base. Source: Hartshorne, Algebraic
Geometry (1977), Chapter III, Theorem 9.9, citation not checked against the text. Source: Stacks Project
(2026), Lemma 36.32.2 (Tag 0B9T) and §33.35 (Tag 089X), checked against source. -/
theorem projectiveFibrePolynomial_locallyConstant (n : ℕ) (S : Over (Spec ↧ℂ)) [IsLocallyNoetherian S.left]
    (I : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (hflat : Flat (I.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom S.hom)) :
    ∃ Q : S.left → Polynomial ℚ, IsLocallyConstant Q ∧
      ∀ x, x ∈ residueFibrePolynomialLocus n I (Q x) :=
  ProjectiveFibrePolynomialProofs.projectiveFibrePolynomial_locallyConstant_aux n S I hflat

example (n : ℕ) (S : Over (Spec ↧ℂ)) [IsLocallyNoetherian S.left]
    (I : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (hflat : Flat (I.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom S.hom)) :
    ∃ Q : S.left → Polynomial ℚ, IsLocallyConstant Q ∧
      ∀ x, x ∈ residueFibrePolynomialLocus n I (Q x) :=
  projectiveFibrePolynomial_locallyConstant n S I hflat

#print axioms projectiveFibrePolynomial_locallyConstant

/-- A prescribed fibre Hilbert polynomial cuts out a clopen subset. Source: Hartshorne, Algebraic
Geometry (1977), Chapter III, Theorem 9.9, citation not checked against the text. Source: Stacks
Project (2026), Lemma 36.32.2 (Tag 0B9T), checked against source. -/
theorem projectiveFibrePolynomial_isClopen (n : ℕ) (S : Over (Spec ↧ℂ)) [IsLocallyNoetherian S.left]
    (I : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (hflat : Flat (I.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom S.hom))
    (P : Polynomial ℚ) : IsClopen (residueFibrePolynomialLocus n I P) :=
  ProjectiveFibrePolynomialProofs.projectiveFibrePolynomial_isClopen_aux n S I hflat P

example (n : ℕ) (S : Over (Spec ↧ℂ)) [IsLocallyNoetherian S.left]
    (I : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (hflat : Flat (I.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom S.hom))
    (P : Polynomial ℚ) : IsClopen (residueFibrePolynomialLocus n I P) :=
  projectiveFibrePolynomial_isClopen n S I hflat P

#print axioms projectiveFibrePolynomial_isClopen

/-- At a geometric point, membership is equivalent to eventual equality of
the dimensions over the geometric point's field with the prescribed polynomial.
Source: Stacks Project (2026), Lemma 30.5.2 (Tag 02KH) and §33.35 (Tag 089X), checked against source. -/
theorem projectiveFibrePolynomial_mem_iff (n : ℕ) (S : Over (Spec ↧ℂ))
    (I : (Product (degreeProjectiveSpace n) S).IdealSheafData) (P : Polynomial ℚ)
    (K : Type) [Field K] [IsAlgClosed K] {s : Spec (CommRingCat.of K) ⟶ Spec ↧ℂ}
    (t : Over.mk s ⟶ S) :
    t.left (IsLocalRing.closedPoint K) ∈ residueFibrePolynomialLocus n I P ↔
      projectiveFibreSectionsMatch n I K t P :=
  ProjectiveFibrePolynomialProofs.projectiveFibrePolynomial_mem_iff_aux n S I P K t

example (n : ℕ) (S : Over (Spec ↧ℂ))
    (I : (Product (degreeProjectiveSpace n) S).IdealSheafData) (P : Polynomial ℚ)
    (K : Type) [Field K] [IsAlgClosed K] {s : Spec (CommRingCat.of K) ⟶ Spec ↧ℂ}
    (t : Over.mk s ⟶ S) :
    t.left (IsLocalRing.closedPoint K) ∈ residueFibrePolynomialLocus n I P ↔
      projectiveFibreSectionsMatch n I K t P :=
  projectiveFibrePolynomial_mem_iff n S I P K t

#print axioms projectiveFibrePolynomial_mem_iff

end HodgeLean.Foundations.Library.Hilbert
