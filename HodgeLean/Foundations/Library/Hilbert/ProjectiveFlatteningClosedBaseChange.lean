module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningClosedBaseChangeProofs

/-! # High-twist base change along a closed immersion of bases (chain B, B6 closed half)

Implication from a closed immersion `g : T ⟶ S` of bases over `ℂ`, `S` affine and locally
Noetherian, to invertibility of the degree-zero base change map of `E_d = π_* 𝒪_Z(d)` along `g`
from one twist on, for any closed subscheme `Z ⊆ ℙⁿ_S`
(`projectiveFlattening_ambientBaseChangeEventually_of_closedImmersion`). The module `F` and the
comparison are written exactly as in `projectiveFlattening_ambientBaseChangeEventually_of_stratum`
(B6, `ProjectiveFlatteningFollowups.lean`), whose body uses this statement as its closed half: an
immersion of affine bases is an open immersion onto its scheme-theoretic image followed by the
closed immersion of the image (Mathlib `Scheme.Hom.toImage`, `Scheme.Hom.imageι`), and the open
half is the open restriction step `pushforwardBaseChangeMap_isIso_of_isOpenImmersion`.

Not claimed: a twist bound uniform in `g` or in `Z`, base change along a morphism that is not a
closed immersion, any statement over a non-affine or non-Noetherian base, or positive
cohomological degrees.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

/-- Base change along a closed immersion of bases commutes with the sections of `𝒪_Z(d)` from one
twist on: for `T = Spec Γ(S)/I`, `Γ(𝒪_Z(d)) ⊗ Γ(S)/I → Γ(𝒪_Z(d)|_T)` is bijective once the first
cohomology of `I·𝒪_Z(d)` and of the kernel of `𝒪_Z(d)^k → I·𝒪_Z(d)` (`k` generators of `I`) vanish,
which Serre vanishing gives for large `d`. Source: Hartshorne, Algebraic Geometry, GTM 52 (1977),
Ch. III, Thm. 5.2(b) (Serre vanishing on `ℙⁿ_A`, `A` Noetherian), applied to
`0 → I·F → F → F/I·F → 0` and `F^k → I·F → 0`; Mumford, Lectures on curves on an algebraic surface
(1966), Lecture 7 (base change for high twists); neither citation checked against the text. -/
theorem projectiveFlattening_ambientBaseChangeEventually_of_closedImmersion
    (n : ℕ) {S T : Over (Spec ↧ℂ)}
    [IsAffine S.left] [IsLocallyNoetherian S.left]
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (g : T ⟶ S) [IsClosedImmersion g.left] :
    ∃ D : ℕ, ∀ d ≥ D,
      let X := degreeProjectiveSpace n
      let p := Limits.pullback.snd X.hom S.hom
      let q := Limits.pullback.snd X.hom T.hom
      let F := (Scheme.Modules.pushforward J.subschemeι).obj
        ((Scheme.Modules.pullback (J.subschemeι ≫ Limits.pullback.fst X.hom S.hom)).obj
          (projectiveDegreeTwist n d))
      IsIso (Scheme.Modules.pushforwardBaseChangeMap p q (productMap X g) g.left
        (HodgeLean.Foundations.Curves.Picard.LineBundles.productMap_isPullback X g).w.symm F) :=
  ProjectiveFlatteningClosedBaseChangeProofs.projectiveFlattening_ambientBaseChangeEventually_of_closedImmersion_aux
    n J g

/-- The statement read at the identity of `S`, which is a closed immersion. -/
example (n : ℕ) {S : Over (Spec ↧ℂ)} [IsAffine S.left] [IsLocallyNoetherian S.left]
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData) :
    ∃ D : ℕ, ∀ d ≥ D,
      IsIso (Scheme.Modules.pushforwardBaseChangeMap
        (Limits.pullback.snd (degreeProjectiveSpace n).hom S.hom)
        (Limits.pullback.snd (degreeProjectiveSpace n).hom S.hom)
        (productMap (degreeProjectiveSpace n) (𝟙 S)) (𝟙 S : S ⟶ S).left
        (HodgeLean.Foundations.Curves.Picard.LineBundles.productMap_isPullback
          (degreeProjectiveSpace n) (𝟙 S)).w.symm
        ((Scheme.Modules.pushforward J.subschemeι).obj
          ((Scheme.Modules.pullback (J.subschemeι ≫
            Limits.pullback.fst (degreeProjectiveSpace n).hom S.hom)).obj
              (projectiveDegreeTwist n d)))) := by
  haveI : IsClosedImmersion (𝟙 S : S ⟶ S).left := inferInstanceAs (IsClosedImmersion (𝟙 S.left))
  obtain ⟨D, hD⟩ := projectiveFlattening_ambientBaseChangeEventually_of_closedImmersion n J (𝟙 S)
  exact ⟨D, fun d hd => hD d hd⟩

#print axioms projectiveFlattening_ambientBaseChangeEventually_of_closedImmersion

end HodgeLean.Foundations.Library.Hilbert
