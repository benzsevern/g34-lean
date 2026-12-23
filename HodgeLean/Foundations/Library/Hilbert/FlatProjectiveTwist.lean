module

public import HodgeLean.Foundations.Library.Hilbert.FlatProjectiveTwistProofs

/-! # Relative Hilbert twist quotients and their evaluated ideals

Implication from a flat fixed-polynomial family in complex projective space over an
affine locally Noetherian base, in degrees depending only on the polynomial and
ambient dimension. The quotient comparison allows any scheme over that base.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules (pushforwardBaseChangeMap)
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap productMap_isPullback)

namespace HodgeLean.Foundations.Library.Hilbert

/-- In high degree the section restriction gives a locally free quotient
of rank `P(d)`, with its canonical comparison after any test-base change.
Source: Nitsure, Construction of Hilbert and Quot Schemes, arXiv:math/0504590v1, §3 Theorem 3.7 and §5 diagram (**); Hartshorne, Algebraic Geometry (1977), Ch. III Theorem 12.11. -/
theorem flatProjectiveTwist_baseChange (n : ℕ) (P : Polynomial ℚ) :
    ∃ D : ℕ, ∀ (T : Over (Spec ↧ℂ)) [IsAffine T.left] [IsLocallyNoetherian T.left]
      (J : (Product (degreeProjectiveSpace n) T).IdealSheafData),
      IsFixedHilbertFamily (degreeProjectiveSpace n) T (projectiveDegreeTwist n) P J →
      ∀ d ≥ D,
        let p := pullback.snd (degreeProjectiveSpace n).hom T.hom
        let q := hilbertTwistRestriction J (projectiveDegreeTwist n d)
        let M := (Scheme.Modules.pullback (pullback.fst (degreeProjectiveSpace n).hom T.hom)).obj
          (projectiveDegreeTwist n d)
        let F := (Scheme.Modules.pushforward J.subschemeι).obj
          ((Scheme.Modules.pullback J.subschemeι).obj M)
        let Q := (Scheme.Modules.pushforward p).map q
        Epi Q ∧
          f5_IsLocallyFreeOfRank ⌊P.eval (d : ℚ)⌋₊ ((Scheme.Modules.pushforward p).obj F) ∧
          ∀ (T' : Over (Spec ↧ℂ)) (b : T' ⟶ T),
            let a := productMap (degreeProjectiveSpace n) b
            let p' := pullback.snd (degreeProjectiveSpace n).hom T'.hom
            let w : p' ≫ b.left = a ≫ p := (productMap_isPullback (degreeProjectiveSpace n) b).w.symm
            IsIso (pushforwardBaseChangeMap p p' a b.left w F) ∧
              f5sheaf_QuotIso ((Scheme.Modules.pullback b.left).map Q)
                (pushforwardBaseChangeMap p p' a b.left w M ≫
                  (Scheme.Modules.pushforward p').map ((Scheme.Modules.pullback a).map q)) :=
  flatProjectiveTwist_baseChange_aux n P

/-- In high degree the relative kernel generates its twist, and evaluating the
kernel of the section restriction recovers the original ideal sheaf.
Source: Nitsure, Construction of Hilbert and Quot Schemes, arXiv:math/0504590v1, §5 diagram (**) and Use of m-Regularity; Mumford, Lectures on Curves on an Algebraic Surface (1966), Ch. 15. -/
theorem flatProjectiveTwist_kernelGenerated (n : ℕ) (P : Polynomial ℚ) :
    ∃ D : ℕ, ∀ (T : Over (Spec ↧ℂ)) [IsAffine T.left] [IsLocallyNoetherian T.left]
      (J : (Product (degreeProjectiveSpace n) T).IdealSheafData),
      IsFixedHilbertFamily (degreeProjectiveSpace n) T (projectiveDegreeTwist n) P J →
      ∀ d ≥ D,
        let p := pullback.snd (degreeProjectiveSpace n).hom T.hom
        let q := hilbertTwistRestriction J (projectiveDegreeTwist n d)
        Epi ((Scheme.Modules.pullbackPushforwardAdjunction p).counit.app (kernel q)) ∧
          hilbertIdealOfSectionQuotient p ((Scheme.Modules.pushforward p).map q) = J :=
  flatProjectiveTwist_kernelGenerated_aux n P

#print axioms flatProjectiveTwist_baseChange
#print axioms flatProjectiveTwist_kernelGenerated

end HodgeLean.Foundations.Library.Hilbert
