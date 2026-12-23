module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.GrassmannianHilbertLocusProofs

/-! # The Hilbert locus in the Grassmannian of degree quotients (H-hilb unit U4)

PAPER: weil-qsqrt3-v1.5.tex l.357 ("the standard argument with relative Hilbert schemes", citing
Voisin II §3.3.2 pp.90-94). The paper is silent on the Grassmannian locus; standard
source Nitsure, FGA Explained ch.5 §5 (arXiv:math/0504590v1), citation not checked against the text.

Implication from the flattening stratum of the evaluated kernel family (U1,
`projectiveFlatteningStratum_factor`), the Grassmannian point of a flat family (U3,
`fixedHilbert_grassmannianPoint`), kernel generation (`flatProjectiveTwist_kernelGenerated`), the
base change of the evaluated quotient (`grassmannianLocusTwistQuotient_baseChange`) and kernel
recovery (`ideal_eq_of_lineRestriction_quotIso`):

* `GrassmannianHilbertStratum.universalIdeal_isFixedHilbertFamily`: the kernel family restricted
  to any stratum is a flat family with Hilbert polynomial `P` (the universal family for U7);
* `grassmannianHilbertLocus_quotientAgreement`: on a flat kernel family over an affine locally
  Noetherian base the tautological quotient is the degree quotient, in high degree;
* `grassmannianHilbertLocus_represents_affine`: in high degree, for every stratum `L` and every
  flat fixed-polynomial family `J` over an affine locally Noetherian `T`, there is exactly one
  `g : T ⟶ Gr` that factors through `L` and pulls the kernel family back to `J`.

Not claimed: universality over non-affine or non-Noetherian test schemes (unit U6), closedness of
the stratum in the Grassmannian (unit U5).
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

/-- The kernel family restricted to a flattening stratum is a flat family in `ℙⁿ` with Hilbert
polynomial `P`: the inclusion of the stratum factors through it by the identity.
Source: Nitsure, Construction of Hilbert and Quot Schemes, arXiv:math/0504590v1 (2005), §5, the
universal family over the Hilbert scheme. -/
theorem GrassmannianHilbertStratum.universalIdeal_isFixedHilbertFamily {n d k : ℕ}
    {P : Polynomial ℚ} (L : GrassmannianHilbertStratum n d k P) :
    IsFixedHilbertFamily (degreeProjectiveSpace n) L.toOver (projectiveDegreeTwist n) P
      L.universalIdeal := by
  refine (L.factor_iff L.toOver L.inclusion).1 ⟨𝟙 _, ?_, fun h hh => ?_⟩
  · simp only [Category.id_comp]
    rfl
  · have hh' : h ≫ L.immersion = 𝟙 _ ≫ L.immersion := by
      rw [Category.id_comp]
      exact hh
    haveI : Mono L.immersion := by
      unfold GrassmannianHilbertStratum.immersion
      infer_instance
    exact (cancel_mono L.immersion).1 hh'

/-- The evaluated tautological kernel vanishes on the subscheme it cuts out: after any base change
`f`, the pulled-back kernel of the section quotient of `i`, mapped to the degree quotient of the
pulled-back evaluated ideal, is zero. Source: Nitsure, Construction of Hilbert and Quot Schemes,
arXiv:math/0504590v1 (2005), §5, diagram (**) (the kernel lies in the degree part of the ideal it
generates), citation not checked against the text. -/
theorem grassmannianLocus_evaluatedKernel_restriction_eq_zero {n d k : ℕ} {H T : Over (Spec ↧ℂ)}
    (i : H ⟶ projectiveDegreeGrassmannian n d k) (f : T ⟶ H) :
    let p := pullback.snd (degreeProjectiveSpace n).hom T.hom
    kernel.ι (f5sheaf_pb f.left (grassmannianLocusSectionQuotient i)) ≫
      projectiveDegreeSectionComparison n d T ≫ (Scheme.Modules.pushforward p).map
        (hilbertTwistRestriction ((grassmannianLocusDegreeIdeal i).comap
          (productMap (degreeProjectiveSpace n) f)) (projectiveDegreeTwist n d)) = 0 :=
  GrassmannianHilbertLocusProofs.grassmannianLocus_evaluatedKernel_restriction_eq_zero_aux i f

/-- An epimorphism between sheaves of modules that are locally free of the same finite rank is an
isomorphism.
Source: Matsumura, Commutative Ring Theory (CUP 1986), Theorem 2.4 (a surjective endomorphism of
a finite module is bijective), applied on stalks; Stacks Project, Tag 05G8. From memory. -/
theorem isIso_of_epi_of_locallyFreeOfRank {X : Scheme.{0}} {F G : X.Modules} {r : ℕ}
    (φ : F ⟶ G) [Epi φ] (hF : f5_IsLocallyFreeOfRank r F) (hG : f5_IsLocallyFreeOfRank r G) :
    IsIso φ :=
  GrassmannianHilbertLocusProofs.isIso_of_epi_of_locallyFreeOfRank_aux φ hF hG

/-- In high degree, on a flat fixed-polynomial kernel family over an affine locally Noetherian
base, the pulled-back tautological quotient and the degree quotient of the family agree.
Source: Nitsure, Construction of Hilbert and Quot Schemes, arXiv:math/0504590v1 (2005), §5,
diagram (**): the kernel of the degree quotient is the pulled-back universal kernel, both being
locally free of the same rank (equal-rank argument, citation not checked against the text). -/
theorem grassmannianHilbertLocus_quotientAgreement (n : ℕ) (P : Polynomial ℚ) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ (T : Over (Spec ↧ℂ)) [IsAffine T.left] [IsLocallyNoetherian T.left]
      (g : T ⟶ projectiveDegreeGrassmannian n d ⌊P.eval (d : ℚ)⌋₊),
      IsFixedHilbertFamily (degreeProjectiveSpace n) T (projectiveDegreeTwist n) P
        ((grassmannianUniversalDegreeIdeal n d ⌊P.eval (d : ℚ)⌋₊).comap
          (productMap (degreeProjectiveSpace n) g)) →
      let p := pullback.snd (degreeProjectiveSpace n).hom T.hom
      f5sheaf_QuotIso (grassmannianLocusSectionQuotient g)
        (projectiveDegreeSectionComparison n d T ≫ (Scheme.Modules.pushforward p).map
          (hilbertTwistRestriction
            ((grassmannianUniversalDegreeIdeal n d ⌊P.eval (d : ℚ)⌋₊).comap
              (productMap (degreeProjectiveSpace n) g))
            (projectiveDegreeTwist n d))) :=
  GrassmannianHilbertLocusProofs.grassmannianHilbertLocus_quotientAgreement_aux n P


/-- In high degree every flattening stratum of the evaluated kernel family represents the flat
fixed-polynomial families over affine locally Noetherian test schemes: each such family is the
pullback of the kernel family along exactly one map to the Grassmannian, and that map factors
through the stratum. Source: Nitsure, Construction of Hilbert and Quot Schemes, arXiv:math/0504590v1
(2005), §5, the Hilbert functor as a locally closed subscheme of the Grassmannian (citation not
checked against the text); FGA Explained (AMS 2005), ch. 5 §5.5. -/
theorem grassmannianHilbertLocus_represents_affine (n : ℕ) (P : Polynomial ℚ) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ (L : GrassmannianHilbertStratum n d ⌊P.eval (d : ℚ)⌋₊ P)
      (T : Over (Spec ↧ℂ)) [IsAffine T.left] [IsLocallyNoetherian T.left]
      (J : (Product (degreeProjectiveSpace n) T).IdealSheafData),
      IsFixedHilbertFamily (degreeProjectiveSpace n) T (projectiveDegreeTwist n) P J →
      ∃! g : T ⟶ projectiveDegreeGrassmannian n d ⌊P.eval (d : ℚ)⌋₊,
        (∃ h : T.left ⟶ L.I.subscheme, h ≫ L.immersion = g.left) ∧
          (grassmannianUniversalDegreeIdeal n d ⌊P.eval (d : ℚ)⌋₊).comap
            (productMap (degreeProjectiveSpace n) g) = J := by
  obtain ⟨D₁, h₁⟩ := fixedHilbert_grassmannianPoint n P
  obtain ⟨D₂, h₂⟩ := flatProjectiveTwist_kernelGenerated n P
  obtain ⟨D₃, h₃⟩ := grassmannianHilbertLocus_quotientAgreement n P
  refine ⟨max D₁ (max D₂ D₃), fun d hd L T _ _ J hJ => ?_⟩
  have hd₁ : d ≥ D₁ := le_trans (le_max_left _ _) hd
  have hd₂ : d ≥ D₂ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd
  have hd₃ : d ≥ D₃ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hd
  obtain ⟨g, hg, huniq⟩ := h₁ T J hJ d hd₁
  have hiso := projectiveDegreeSectionComparison_isIso n d T
  have hline := GrassmannianDegreeQuotientProofs.productDegreeTwist_line n d T
  have hcomap : (grassmannianUniversalDegreeIdeal n d ⌊P.eval (d : ℚ)⌋₊).comap
      (productMap (degreeProjectiveSpace n) g) = J :=
    ideal_eq_of_lineRestriction_quotIso _ _ _ hline
      (grassmannianLocusTwistQuotient_baseChange (𝟙 _) g J hiso (h₂ T J hJ d hd₂).1
        ((GrassmannianHilbertLocusProofs.sectionQuotient_pb_id g).trans hg))
  have hfam := hcomap ▸ hJ
  refine ⟨g, ⟨?_, hcomap⟩, fun g' hg' => ?_⟩
  · obtain ⟨h, hh, -⟩ := (L.factor_iff T g).2 hfam
    exact ⟨h, hh⟩
  · obtain ⟨-, hJ'⟩ := hg'
    have hA := h₃ d hd₃ T g' (hJ' ▸ hJ)
    subst hJ'
    exact huniq g' hA

#print axioms GrassmannianHilbertStratum.universalIdeal_isFixedHilbertFamily
#print axioms grassmannianLocus_evaluatedKernel_restriction_eq_zero
#print axioms isIso_of_epi_of_locallyFreeOfRank
#print axioms grassmannianHilbertLocus_quotientAgreement
#print axioms grassmannianHilbertLocus_represents_affine

end HodgeLean.Foundations.Library.Hilbert
