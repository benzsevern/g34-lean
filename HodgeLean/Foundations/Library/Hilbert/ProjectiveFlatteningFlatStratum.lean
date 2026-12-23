module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningFlatStratumProofs

/-! # Flat strata base change in high twist (H-hilb unit U1c, statement 2)

Implication from flatness of a closed subscheme `Z ⊆ ℙⁿ_S`, `S` affine and locally Noetherian,
to universal base change of `E_d = π_* 𝒪_Z(d)` from one twist on: for every `T → S` over `ℂ`,
the canonical comparison `g^* π_* 𝒪_Z(d) ⟶ π'_* a^* 𝒪_Z(d)` is invertible for `d ≥ D`
(`projectiveFlattening_flatStratum_baseChangeEventually`). The module `F` and the comparison are
written exactly as in the consumer B5, `projectiveFlattening_ambientResidueSectionsEventually`
(`ProjectiveFlatteningRanks.lean`), which reads them only at residue points. No Hilbert
polynomial is fixed, so this applies on a stratum where several polynomials occur, unlike main's
`flatProjectiveTwist_baseChange`.

The second statement, `projectiveFlattening_twistRestriction_serreVanishing`, is Serre vanishing
for `𝒪_Z(d)` on `ℙⁿ_S` with no flatness hypothesis; its body uses
it together with statement 1 (`projective_flat_fibre_HSucc_zero_of_total`).

Not claimed: a twist bound uniform in `Z`, any statement over a non-affine or non-Noetherian base,
or anything without flatness.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

/-- Serre vanishing for `𝒪_Z(d)` on `ℙⁿ_S` over an affine Noetherian base: one twist bound kills
the positive Čech cohomology of `i_* (pr₁ ∘ i)^* 𝒪(d)` on some ordered affine cover.
Source: Hartshorne, Algebraic Geometry, GTM 52, Springer 1977, Ch. III Thm. 5.2(b) (Serre
vanishing on `ℙⁿ_A`, `A` Noetherian) with Ch. II Ex. 5.1(d) (projection formula for
`i_* 𝒪_Z ⊗ 𝒪(d)`), citation not checked against the text. -/
theorem projectiveFlattening_twistRestriction_serreVanishing (n : ℕ)
    {S : Over (Spec ↧ℂ)} [IsAffine S.left] [IsLocallyNoetherian S.left]
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData) :
    ∃ D : ℕ, ∀ d ≥ D,
      ∃ L : (pullback (degreeProjectiveSpace n).hom S.hom).OrderedAffineCover, ∀ q : ℕ,
        Subsingleton ((Scheme.Modules.toOModulePresheaf
          (pullback.snd (degreeProjectiveSpace n).hom S.hom ≫ S.left.isoSpec.hom)
          ((Scheme.Modules.pushforward J.subschemeι).obj
            ((Scheme.Modules.pullback (J.subschemeι ≫ pullback.fst (degreeProjectiveSpace n).hom
              S.hom)).obj (projectiveDegreeTwist n d)))).HSucc L q) :=
  ProjectiveFlatteningFlatStratumProofs.projectiveFlattening_twistRestriction_serreVanishing_aux n J

/-- The Serre statement read in Čech degree one. -/
example (n : ℕ) {S : Over (Spec ↧ℂ)} [IsAffine S.left] [IsLocallyNoetherian S.left]
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData) :
    ∃ D : ℕ, ∀ d ≥ D,
      ∃ L : (pullback (degreeProjectiveSpace n).hom S.hom).OrderedAffineCover,
        Subsingleton ((Scheme.Modules.toOModulePresheaf
          (pullback.snd (degreeProjectiveSpace n).hom S.hom ≫ S.left.isoSpec.hom)
          ((Scheme.Modules.pushforward J.subschemeι).obj
            ((Scheme.Modules.pullback (J.subschemeι ≫ pullback.fst (degreeProjectiveSpace n).hom
              S.hom)).obj (projectiveDegreeTwist n d)))).HSucc L 0) := by
  obtain ⟨D, hD⟩ := projectiveFlattening_twistRestriction_serreVanishing n J
  exact ⟨D, fun d hd => (hD d hd).imp fun _ h => h 0⟩

/-- Statement 2 of H-hilb unit U1c. On a flat stratum the ambient comparison of `E_d` commutes
with every base change `T → S` from one twist on.
Source: Nitsure, Construction of Hilbert and Quot Schemes, arXiv:math/0504590v1 (2005),
§4 Theorem 4.3, step (C), checked against source; Hartshorne, Algebraic Geometry, GTM 52,
Springer 1977, Ch. III Thm. 12.11 with Thm. 5.2(b), citation not checked against the text. -/
theorem projectiveFlattening_flatStratum_baseChangeEventually (n : ℕ)
    {S : Over (Spec ↧ℂ)} [IsAffine S.left] [IsLocallyNoetherian S.left]
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (hJ : Flat (J.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom S.hom)) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ (T : Over (Spec ↧ℂ)) (g : T ⟶ S),
      let X := degreeProjectiveSpace n
      let a := productMap X g
      let p := pullback.snd X.hom S.hom
      let q := pullback.snd X.hom T.hom
      let F := (Scheme.Modules.pushforward J.subschemeι).obj
        ((Scheme.Modules.pullback (J.subschemeι ≫ pullback.fst X.hom S.hom)).obj
          (projectiveDegreeTwist n d))
      IsIso (Scheme.Modules.pushforwardBaseChangeMap p q a g.left
        (HodgeLean.Foundations.Curves.Picard.LineBundles.productMap_isPullback X g).w.symm F) :=
  ProjectiveFlatteningFlatStratumProofs.projectiveFlattening_flatStratum_baseChangeEventually_aux
    n J hJ

/-- Statement 2 read along the identity of `S`. -/
example (n : ℕ) {S : Over (Spec ↧ℂ)} [IsAffine S.left] [IsLocallyNoetherian S.left]
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (hJ : Flat (J.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom S.hom)) :
    ∃ D : ℕ, ∀ d ≥ D,
      IsIso (Scheme.Modules.pushforwardBaseChangeMap
        (pullback.snd (degreeProjectiveSpace n).hom S.hom)
        (pullback.snd (degreeProjectiveSpace n).hom S.hom)
        (productMap (degreeProjectiveSpace n) (𝟙 S)) (𝟙 S : S ⟶ S).left
        (HodgeLean.Foundations.Curves.Picard.LineBundles.productMap_isPullback
          (degreeProjectiveSpace n) (𝟙 S)).w.symm
        ((Scheme.Modules.pushforward J.subschemeι).obj
          ((Scheme.Modules.pullback (J.subschemeι ≫
            pullback.fst (degreeProjectiveSpace n).hom S.hom)).obj (projectiveDegreeTwist n d)))) := by
  obtain ⟨D, hD⟩ := projectiveFlattening_flatStratum_baseChangeEventually n J hJ
  exact ⟨D, fun d hd => hD d hd S (𝟙 S)⟩

end HodgeLean.Foundations.Library.Hilbert
