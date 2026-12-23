module

public import HodgeLean.Foundations.Library.Hilbert.FixedHilbertFamilyDefs
public import HodgeLean.Foundations.Library.Hilbert.GrassmannianDegreeQuotientDefs
public import HodgeLean.Foundations.Library.Hilbert.HomogeneousQuotientBaseChange
public import HodgeLean.Foundations.Library.Hilbert.RelativeHilbertSectionQuotient
public import HodgeLean.Foundations.Library.Hilbert.GrassmannianRankLocusDefs

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

/-- The high-twist section sheaf whose pullbacks give the rank tests.
Source: Nitsure, Construction of Hilbert and Quot Schemes, arXiv:math/0504590v1 (2005), §4 Theorem 4.3. -/
abbrev projectiveFlatteningSections (n : ℕ) {S : Over (Spec ↧ℂ)}
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData) (d : ℕ) : S.left.Modules :=
  (Scheme.Modules.pushforward (J.subschemeι ≫
    pullback.snd (degreeProjectiveSpace n).hom S.hom)).obj
      ((Scheme.Modules.pullback (J.subschemeι ≫
        pullback.fst (degreeProjectiveSpace n).hom S.hom)).obj (projectiveDegreeTwist n d))

/-- The degree-zero cohomology of the two-term finite free presentation.
Source: Nitsure, Construction of Hilbert and Quot Schemes, arXiv:math/0504590v1 (2005), §4 Theorem 4.3, relative dimension zero. -/
abbrev projectiveFlatteningCokernel {R : Type*} [CommRing R] {a b : ℕ}
    (M : Matrix (Fin b) (Fin a) R) :=
  (Fin b → R) ⧸ LinearMap.range M.mulVecLin

#print axioms projectiveFlatteningSections
#print axioms projectiveFlatteningCokernel

end HodgeLean.Foundations.Library.Hilbert
