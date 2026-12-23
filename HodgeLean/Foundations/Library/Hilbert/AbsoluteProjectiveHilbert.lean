module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.AbsoluteProjectiveHilbertProofs

/-! # The absolute Hilbert scheme of projective space

For each `N` and `P`, the Hilbert functor of `ℙᴺ` with polynomial `P` has a projective
representative over `ℂ` with a universal family on all test schemes. This is the input to
`productHilbertRepresentative` in the form of `AbsoluteProjectiveHilbert`.
The inherited construction uses a closed high-degree Grassmannian stratum and extends its
representing property from affine locally Noetherian tests to all tests.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Curves.Picard.Families (productMap)

namespace HodgeLean.Foundations.Library.Hilbert

/-- The Hilbert functor of `ℙᴺ` with polynomial `P` is represented by a projective scheme over `ℂ`
carrying a universal family: every flat fixed-polynomial family over every test scheme `T` is the
pullback of the universal family along exactly one map `T ⟶ H`.
Source: Nitsure, Construction of Hilbert and Quot Schemes, arXiv:math/0504590v1 (2005), Theorem 5.1
(Grothendieck), p. 24 (checked against source). Specialize Quot over the Noetherian base
`Spec ℂ` to `E = 𝒪`. The Lean descent and gluing steps give classification on all test schemes. -/
theorem absoluteProjectiveHilbert (N : ℕ) (P : Polynomial ℚ) :
    ∃ (H : Over (Spec ↧ℂ)) (_ : IsProjective H.hom)
      (Z : (fixedHilbertPresheaf (degreeProjectiveSpace N) (projectiveDegreeTwist N) P).obj
        (Opposite.op H)),
      ∀ (T : Over (Spec ↧ℂ))
        (D : (fixedHilbertPresheaf (degreeProjectiveSpace N) (projectiveDegreeTwist N) P).obj
          (Opposite.op T)),
        ∃! g : T ⟶ H, Z.val.comap (productMap (degreeProjectiveSpace N) g) = D.val :=
  AbsoluteProjectiveHilbertProofs.absoluteProjectiveHilbert_aux N P

#print axioms absoluteProjectiveHilbert

end HodgeLean.Foundations.Library.Hilbert
