module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFlatteningClosedRestrictionProofs

/-! # Restriction of high-twist sections to the base change along a closed immersion (B6c)

Implication from a closed immersion `g : T ⟶ S` of bases over `ℂ`, `S` affine and locally
Noetherian, and a closed subscheme `Z ⊆ ℙⁿ_S`, to two statements about the global section unit
`Γ(ℙⁿ_S, 𝒪_Z(d)) → Γ(ℙⁿ_T, 𝒪_Z(d)|_{ℙⁿ_T})` from one twist on, with `𝒪_Z(d)` written as the module
`F = i_* (pr₁ ∘ i)^* 𝒪(d)` of the closed half of B6:

* `projectiveFlattening_closedRestriction_surjective`: the unit is surjective;
* `projectiveFlattening_closedRestriction_kernel`: every section it kills lies in
  `I • Γ(ℙⁿ_S, F)`, `I = ker(Γ(S) → Γ(T))`.

Together with the generic step
`ProjectiveFlatteningClosedRestrictionSteps.pushforwardBaseChangeMap_isIso_of_sectionUnit` they
give the body of `projectiveFlattening_ambientBaseChangeEventually_of_closedImmersion` (B6c):
on global sections the base change map is `Γ(T) ⊗_{Γ(S)} Γ(F) → Γ(F|_{ℙⁿ_T})`, and both sides are
quasi-coherent on the affine `T`.

Not claimed: a twist bound uniform in `g` or `Z`, a statement for a morphism that is not a closed
immersion, or anything in positive cohomological degree.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

/-- In high twist, every section of `𝒪_Z(d)` over `ℙⁿ_T` extends to `ℙⁿ_S`, for a closed immersion
`T ⟶ S` of an affine Noetherian base: with `a : ℙⁿ_T ⟶ ℙⁿ_S` and the sequence
`0 → K → F(d) → a_* a^* F(d) → 0` of coherent sheaves (`K = I·F(d)`), the cokernel of
`Γ(F(d)) → Γ(a^* F(d))` embeds in `H¹(K)`, which vanishes for large `d`. Source: Hartshorne,
Algebraic Geometry, GTM 52 (1977), Ch. III, Thm. 5.2(b) (Serre vanishing on `ℙⁿ_A`, `A` Noetherian)
applied to `K`, with Ch. II, Prop. 5.9 (the ideal sheaf of a closed subscheme is coherent) and Prop.
5.7 (images of coherent sheaves are coherent), so `K` is coherent, and the long exact sequence of
Ch. III, Thm. 1.1A; citation not checked against the text. -/
theorem projectiveFlattening_closedRestriction_surjective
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
      Function.Surjective (HodgeLean.Foundations.Library.BaseChange.sectionUnitOn
        (productMap X g) F (p ⁻¹ᵁ ⊤) (q ⁻¹ᵁ ⊤)
        (HodgeLean.Foundations.Library.BaseChange.pushforwardBaseChange_preimage_le p q
          (productMap X g) g.left
          (HodgeLean.Foundations.Curves.Picard.LineBundles.productMap_isPullback X g).w.symm
          ⊤ ⊤ g.left.preimage_top.ge)) :=
  ProjectiveFlatteningClosedRestrictionProofs.projectiveFlattening_closedRestriction_surjective_aux
    n J g

/-- In high twist, a section of `𝒪_Z(d)` on `ℙⁿ_S` that vanishes on `ℙⁿ_T`, for a closed
immersion `T ⟶ S` of an affine Noetherian base with ideal `I = ker(Γ(S) → Γ(T))`, lies in
`I • Γ(𝒪_Z(d))`: with generators `f₁, …, f_k` of `I`, the kernel `K = I·F(d)` of
`F(d) → a_* a^* F(d)` is the image of `F(d)^k → F(d)`, `(sᵢ) ↦ Σ fᵢ sᵢ`, and `Γ(F(d)^k) → Γ(K)` is
surjective once the first cohomology of the kernel of `F(d)^k → K` vanishes, which holds for
large `d`.
Source: Hartshorne, Algebraic Geometry, GTM 52 (1977), Ch. III, Thm. 5.2(b) (Serre vanishing on
`ℙⁿ_A`, `A` Noetherian) applied to the kernel of `F^k → I·F`, with Ch. II, Prop. 5.7
(coherence of kernels and images) and Prop. 5.9 (coherence of the ideal sheaf); Mumford,
Lectures on curves on an algebraic surface, Ann. of Math. Studies 59 (1966), Lecture 7 (base
change for high twists); neither citation checked against the text. -/
theorem projectiveFlattening_closedRestriction_kernel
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
      ∀ s : Γ((Scheme.Modules.pushforward p).obj F, ⊤),
        HodgeLean.Foundations.Library.BaseChange.sectionUnitOn
          (productMap X g) F (p ⁻¹ᵁ ⊤) (q ⁻¹ᵁ ⊤)
          (HodgeLean.Foundations.Library.BaseChange.pushforwardBaseChange_preimage_le p q
            (productMap X g) g.left
            (HodgeLean.Foundations.Curves.Picard.LineBundles.productMap_isPullback X g).w.symm
            ⊤ ⊤ g.left.preimage_top.ge) s = 0 →
          s ∈ RingHom.ker (g.left.appLE ⊤ ⊤ g.left.preimage_top.ge).hom •
            (⊤ : Submodule Γ(S.left, ⊤) Γ((Scheme.Modules.pushforward p).obj F, ⊤)) :=
  ProjectiveFlatteningClosedRestrictionProofs.projectiveFlattening_closedRestriction_kernel_aux
    n J g

/-- The surjectivity read at the identity of `S`, which is a closed immersion. -/
example (n : ℕ) {S : Over (Spec ↧ℂ)} [IsAffine S.left] [IsLocallyNoetherian S.left]
    (J : (Product (degreeProjectiveSpace n) S).IdealSheafData) :
    ∃ D : ℕ, ∀ d ≥ D,
      Function.Surjective (HodgeLean.Foundations.Library.BaseChange.sectionUnitOn
        (productMap (degreeProjectiveSpace n) (𝟙 S))
        ((Scheme.Modules.pushforward J.subschemeι).obj
          ((Scheme.Modules.pullback (J.subschemeι ≫
            Limits.pullback.fst (degreeProjectiveSpace n).hom S.hom)).obj
              (projectiveDegreeTwist n d)))
        ((Limits.pullback.snd (degreeProjectiveSpace n).hom S.hom) ⁻¹ᵁ ⊤)
        ((Limits.pullback.snd (degreeProjectiveSpace n).hom S.hom) ⁻¹ᵁ ⊤)
        (HodgeLean.Foundations.Library.BaseChange.pushforwardBaseChange_preimage_le
          (Limits.pullback.snd (degreeProjectiveSpace n).hom S.hom)
          (Limits.pullback.snd (degreeProjectiveSpace n).hom S.hom)
          (productMap (degreeProjectiveSpace n) (𝟙 S)) (𝟙 S : S ⟶ S).left
          (HodgeLean.Foundations.Curves.Picard.LineBundles.productMap_isPullback
            (degreeProjectiveSpace n) (𝟙 S)).w.symm
          ⊤ ⊤ (𝟙 S : S ⟶ S).left.preimage_top.ge)) := by
  have : IsClosedImmersion (𝟙 S : S ⟶ S).left := inferInstanceAs (IsClosedImmersion (𝟙 S.left))
  obtain ⟨D, hD⟩ := projectiveFlattening_closedRestriction_surjective n J (𝟙 S)
  exact ⟨D, fun d hd => hD d hd⟩

#print axioms projectiveFlattening_closedRestriction_surjective
#print axioms projectiveFlattening_closedRestriction_kernel

end HodgeLean.Foundations.Library.Hilbert
