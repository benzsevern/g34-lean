module
-- shake: keep-all

public import HodgeLean.Foundations.Analytic.AnalytificationChowProjective
public import HodgeLean.Foundations.Library.Hilbert.FixedHilbertAffineGluing
public import HodgeLean.Foundations.Library.Hilbert.FixedHilbertNoetherianDescent
public import HodgeLean.Foundations.Library.Hilbert.FixedHilbertRepresentationDefs
public import HodgeLean.Foundations.Library.Hilbert.GrassmannianHilbertClosed
public import HodgeLean.Foundations.Library.Hilbert.ProjectiveEmbeddedDescent

/-! # Inherited proof steps for the absolute Hilbert scheme of projective space

The high-degree closed Grassmannian stratum represents fixed Hilbert families over affine
locally Noetherian tests. The projectivity and classification steps use main's Grassmannian
locus. The extension to all test schemes uses main's polynomial stratum, equality descent
and affine gluing.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap ideal_pullback_comp
  ideal_parameter_square)

namespace HodgeLean.Foundations.Library.Hilbert.AbsoluteProjectiveHilbertStepsProofs

/-- Every fixed Hilbert family of `ℙᴺ` over an affine test scheme is the pullback of a fixed
Hilbert family over an affine locally Noetherian scheme.
Source: Grothendieck, EGA IV₃ (Publ. IHÉS 28, 1966), Thm. 8.8.2 (finite presentation descent,
checked against source). The embedded flat refinement and polynomial stratum use the Lean
suppliers `projectiveFlattening_exists_flat_refinement` and
`projectiveHilbert_exists_polynomialStratum`. -/
private theorem projectiveHilbert_exists_affineNoetherian_model (N : ℕ) (P : Polynomial ℚ)
    (T : Over (Spec ↧ℂ)) [IsAffine T.left]
    (D : (fixedHilbertPresheaf (degreeProjectiveSpace N) (projectiveDegreeTwist N) P).obj
      (Opposite.op T)) :
    ∃ (S : Over (Spec ↧ℂ)) (_ : IsAffine S.left) (_ : IsLocallyNoetherian S.left) (f : T ⟶ S)
      (D' : (fixedHilbertPresheaf (degreeProjectiveSpace N) (projectiveDegreeTwist N) P).obj
        (Opposite.op S)),
      D'.val.comap (productMap (degreeProjectiveSpace N) f) = D.val := by
  have hD := D.property
  obtain ⟨hflat, hfp, hqc, hqs, hpol⟩ := hD
  obtain ⟨S, aS, nS, g, I, -, hIfp, hIeq⟩ :=
    projectiveFlattening_exists_finiteType_embeddedModel N T D.val hfp hqc hqs
  haveI := aS
  haveI := nS
  have hflatg : Flat ((I.comap (productMap (degreeProjectiveSpace N) g)).subschemeι ≫
      pullback.snd (degreeProjectiveSpace N).hom T.hom) := by
    rw [hIeq]
    exact hflat
  obtain ⟨S₁, a₁, n₁, f₁, h₁, hfh, -, hflat₁⟩ :=
    projectiveFlattening_exists_flat_refinement N g I hIfp hflatg
  haveI := a₁
  haveI := n₁
  have hfp₁ : LocallyOfFinitePresentation
      ((I.comap (productMap (degreeProjectiveSpace N) h₁)).subschemeι ≫
        pullback.snd (degreeProjectiveSpace N).hom S₁.hom) :=
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation)
      (ideal_parameter_square (degreeProjectiveSpace N) h₁ I) hIfp
  have hcomp : (I.comap (productMap (degreeProjectiveSpace N) h₁)).comap
      (productMap (degreeProjectiveSpace N) f₁) = D.val := by
    rw [← ideal_pullback_comp, hfh, hIeq]
  have hpol₁ : HasGeometricHilbertPolynomial (degreeProjectiveSpace N) T
      (projectiveDegreeTwist N) P ((I.comap (productMap (degreeProjectiveSpace N) h₁)).comap
        (productMap (degreeProjectiveSpace N) f₁)) := by
    rw [hcomp]
    exact hpol
  obtain ⟨S₂, a₂, n₂, f₂, h₂, hfh₂, hfam⟩ :=
    projectiveHilbert_exists_polynomialStratum N P f₁
      (I.comap (productMap (degreeProjectiveSpace N) h₁)) hflat₁ hfp₁ hpol₁
  refine ⟨S₂, a₂, n₂, f₂, ⟨_, hfam⟩, ?_⟩
  change ((I.comap (productMap (degreeProjectiveSpace N) h₁)).comap
      (productMap (degreeProjectiveSpace N) h₂)).comap (productMap (degreeProjectiveSpace N) f₂) =
    D.val
  rw [← ideal_pullback_comp, hfh₂, hcomp]

/-- Uniqueness half for affine test schemes: if `Z` pulls back along unique maps over affine
locally Noetherian test schemes, two maps from an affine test scheme pulling `Z` back to the same
ideal are equal.
Source: Grothendieck, EGA IV₃ (Publ. IHÉS 28, 1966), Thm. 8.8.2 and Thm. 8.5.2 (descent of
morphisms and equality of pulled-back ideals, checked against source). -/
private theorem projectiveHilbert_hom_eq_of_affineNoetherian (N : ℕ) (P : Polynomial ℚ)
    (H : Over (Spec ↧ℂ)) [LocallyOfFiniteType H.hom]
    (Z : (fixedHilbertPresheaf (degreeProjectiveSpace N) (projectiveDegreeTwist N) P).obj
      (Opposite.op H))
    (hZ : ∀ (T : Over (Spec ↧ℂ)) [IsAffine T.left] [IsLocallyNoetherian T.left]
      (D : (fixedHilbertPresheaf (degreeProjectiveSpace N) (projectiveDegreeTwist N) P).obj
        (Opposite.op T)),
      ∃! g : T ⟶ H, Z.val.comap (productMap (degreeProjectiveSpace N) g) = D.val)
    {T : Over (Spec ↧ℂ)} [IsAffine T.left] (g₁ g₂ : T ⟶ H)
    (h : Z.val.comap (productMap (degreeProjectiveSpace N) g₁) =
      Z.val.comap (productMap (degreeProjectiveSpace N) g₂)) : g₁ = g₂ := by
  obtain ⟨S, aS, nS, f, g₁', g₂', h₁, h₂, h'⟩ :=
    projectiveHilbert_hom_eq_descends N P H Z g₁ g₂ h
  haveI := aS
  haveI := nS
  obtain ⟨g₀, -, hg₀⟩ :=
    hZ S ((fixedHilbertPresheaf (degreeProjectiveSpace N) (projectiveDegreeTwist N) P).map
      g₁'.op Z)
  have e : g₁' = g₂' := (hg₀ g₁' rfl).trans (hg₀ g₂' h'.symm).symm
  rw [← h₁, ← h₂, e]

/-- Universality of a fixed Hilbert family of `ℙᴺ` over a scheme `H` locally of finite type over
`ℂ`, known for affine locally Noetherian test schemes, holds for every test scheme over `ℂ`.
Source: Grothendieck, EGA IV₃ (Publ. IHÉS 28, 1966), Thm. 8.8.2 and Thm. 8.5.2 (checked against
source) for the affine descent steps, and `fixedHilbert_universal_of_affine` for Zariski gluing. -/
theorem fixedHilbert_universal_of_affineNoetherian (N : ℕ) (P : Polynomial ℚ)
    (H : Over (Spec ↧ℂ)) [LocallyOfFiniteType H.hom]
    (Z : (fixedHilbertPresheaf (degreeProjectiveSpace N) (projectiveDegreeTwist N) P).obj
      (Opposite.op H))
    (hZ : ∀ (T : Over (Spec ↧ℂ)) [IsAffine T.left] [IsLocallyNoetherian T.left]
      (D : (fixedHilbertPresheaf (degreeProjectiveSpace N) (projectiveDegreeTwist N) P).obj
        (Opposite.op T)),
      ∃! g : T ⟶ H, Z.val.comap (productMap (degreeProjectiveSpace N) g) = D.val)
    (T : Over (Spec ↧ℂ))
    (D : (fixedHilbertPresheaf (degreeProjectiveSpace N) (projectiveDegreeTwist N) P).obj
      (Opposite.op T)) :
    ∃! g : T ⟶ H, Z.val.comap (productMap (degreeProjectiveSpace N) g) = D.val := by
  refine fixedHilbert_universal_of_affine _ _ P H Z (fun T _ D => ?_) T D
  obtain ⟨S, aS, nS, f, D', hD'⟩ := projectiveHilbert_exists_affineNoetherian_model N P T D
  haveI := aS
  haveI := nS
  obtain ⟨g', hg', -⟩ := hZ S D'
  have hfg : Z.val.comap (productMap (degreeProjectiveSpace N) (f ≫ g')) = D.val := by
    rw [ideal_pullback_comp, hg', hD']
  exact ⟨f ≫ g', hfg, fun g₁ hg₁ =>
    projectiveHilbert_hom_eq_of_affineNoetherian N P H Z hZ g₁ (f ≫ g') (hg₁.trans hfg.symm)⟩

/-- A stratum whose immersion is a closed immersion is projective over `ℂ`: it is a closed subscheme
of the projective Grassmannian. Source: EGA II (1961), Prop. 5.5.5 (ii) (a closed immersion followed
by a projective morphism is projective), and EGA I (1960), §9.7.5 (the Grassmannian is projective),
citation not checked against the text. -/
private theorem stratum_isProjective {n d k : ℕ} {P : Polynomial ℚ}
    (L : GrassmannianHilbertStratum n d k P) [IsClosedImmersion L.immersion] :
    IsProjective L.toOver.hom := by
  haveI := f5_grassmannianOver_projective k (projectiveDegreeRank n d) (Spec ↧ℂ)
    f5_complexStructure
  exact HodgeLean.Foundations.Analytic.AnalytificationChow_isProjective_comp_of_isClosedImmersion
    L.immersion (projectiveDegreeGrassmannian n d k).hom

/-- Over a test scheme `T` where every flat fixed-polynomial family is the pullback of the kernel
family along exactly one map to the Grassmannian, and that map factors through the stratum, the
universal family of the stratum classifies every such family by a unique map `T ⟶ L.toOver`.
Source: Nitsure, Construction of Hilbert and Quot Schemes, arXiv:math/0504590v1 (2005), Theorem 5.2
and its m-regularity proof, pp. 25–27 (checked against source). -/
private theorem stratum_universal_of_represents {n d k : ℕ} {P : Polynomial ℚ}
    (L : GrassmannianHilbertStratum n d k P) (T : Over (Spec ↧ℂ))
    (hT : ∀ J : (Product (degreeProjectiveSpace n) T).IdealSheafData,
      IsFixedHilbertFamily (degreeProjectiveSpace n) T (projectiveDegreeTwist n) P J →
      ∃! g : T ⟶ projectiveDegreeGrassmannian n d k,
        (∃ h : T.left ⟶ L.I.subscheme, h ≫ L.immersion = g.left) ∧
          (grassmannianUniversalDegreeIdeal n d k).comap
            (productMap (degreeProjectiveSpace n) g) = J)
    (D : (fixedHilbertPresheaf (degreeProjectiveSpace n) (projectiveDegreeTwist n) P).obj
      (Opposite.op T)) :
    ∃! f : T ⟶ L.toOver, L.universalIdeal.comap (productMap (degreeProjectiveSpace n) f) = D.val := by
  obtain ⟨g, ⟨⟨h, hh⟩, hg⟩, huniq⟩ := hT D.val D.property
  have hw : h ≫ L.toOver.hom = T.hom := by
    show h ≫ L.immersion ≫ (projectiveDegreeGrassmannian n d k).hom = T.hom
    rw [← Category.assoc, hh, Over.w g]
  let f : T ⟶ L.toOver := Over.homMk h hw
  have hf : f ≫ L.inclusion = g := by
    apply Over.OverMorphism.ext
    show h ≫ L.immersion = g.left
    exact hh
  have hcomap : ∀ f' : T ⟶ L.toOver,
      L.universalIdeal.comap (productMap (degreeProjectiveSpace n) f') =
        (grassmannianUniversalDegreeIdeal n d k).comap
          (productMap (degreeProjectiveSpace n) (f' ≫ L.inclusion)) := by
    intro f'
    rw [HodgeLean.Foundations.Curves.Picard.Families.productMap_comp,
      Scheme.IdealSheafData.comap_comp] <;> rfl
  haveI : Mono L.immersion := by
    unfold GrassmannianHilbertStratum.immersion
    infer_instance
  refine ⟨f, ?_, fun f' hf' => ?_⟩
  · show L.universalIdeal.comap (productMap (degreeProjectiveSpace n) f) = D.val
    rw [hcomap, hf]
    exact hg
  · have h' : f' ≫ L.inclusion = g := huniq _ ⟨⟨f'.left, rfl⟩, (hcomap f').symm.trans hf'⟩
    have hl : f'.left ≫ L.immersion = f.left ≫ L.immersion :=
      congrArg (fun x => x.left) (h'.trans hf.symm)
    exact Over.OverMorphism.ext ((cancel_mono L.immersion).1 hl)

/-- H2 from the extension step: given that, for every scheme `H` locally of finite type over
`ℂ`, a family universal for affine locally Noetherian test schemes is universal for every test
scheme (`hext`, the shape of `fixedHilbert_universal_of_affineNoetherian`), the Hilbert functor of
`ℙᴺ` with polynomial `P` is represented by a projective scheme with a universal family, the chosen
Hilbert locus in a Grassmannian of high-degree quotients.
Source: Nitsure, Construction of Hilbert and Quot Schemes, arXiv:math/0504590v1 (2005), Theorem 5.1
(Grothendieck), p. 24, and Theorem 5.2 with its m-regularity proof, pp. 25–27 (checked against
source). Theorem 5.1 assumes a Noetherian base and gives the Hilbert case at `E = 𝒪`. -/
theorem absoluteProjectiveHilbert_of_extension (N : ℕ) (P : Polynomial ℚ)
    (hext : ∀ (H : Over (Spec ↧ℂ)) [LocallyOfFiniteType H.hom]
      (Z : (fixedHilbertPresheaf (degreeProjectiveSpace N) (projectiveDegreeTwist N) P).obj
        (Opposite.op H)),
      (∀ (T : Over (Spec ↧ℂ)) [IsAffine T.left] [IsLocallyNoetherian T.left]
        (D : (fixedHilbertPresheaf (degreeProjectiveSpace N) (projectiveDegreeTwist N) P).obj
          (Opposite.op T)),
        ∃! g : T ⟶ H, Z.val.comap (productMap (degreeProjectiveSpace N) g) = D.val) →
      ∀ (T : Over (Spec ↧ℂ))
        (D : (fixedHilbertPresheaf (degreeProjectiveSpace N) (projectiveDegreeTwist N) P).obj
          (Opposite.op T)),
        ∃! g : T ⟶ H, Z.val.comap (productMap (degreeProjectiveSpace N) g) = D.val) :
    ∃ (H : Over (Spec ↧ℂ)) (_ : IsProjective H.hom)
      (Z : (fixedHilbertPresheaf (degreeProjectiveSpace N) (projectiveDegreeTwist N) P).obj
        (Opposite.op H)),
      ∀ (T : Over (Spec ↧ℂ))
        (D : (fixedHilbertPresheaf (degreeProjectiveSpace N) (projectiveDegreeTwist N) P).obj
          (Opposite.op T)),
        ∃! g : T ⟶ H, Z.val.comap (productMap (degreeProjectiveSpace N) g) = D.val := by
  obtain ⟨D₁, h₁⟩ := grassmannianHilbertLocus_represents_affine N P
  obtain ⟨D₂, h₂⟩ := grassmannianHilbertLocus_isClosed N P
  let L := grassmannianHilbertLocus N (max D₁ D₂) ⌊P.eval ((max D₁ D₂ : ℕ) : ℚ)⌋₊ P
  haveI : IsClosedImmersion L.immersion := h₂ (max D₁ D₂) (le_max_right _ _) L
  haveI hproj : IsProjective L.toOver.hom := stratum_isProjective L
  refine ⟨L.toOver, hproj, ⟨L.universalIdeal, L.universalIdeal_isFixedHilbertFamily⟩, ?_⟩
  haveI : LocallyOfFiniteType L.toOver.hom := inferInstance
  refine hext L.toOver ⟨L.universalIdeal, L.universalIdeal_isFixedHilbertFamily⟩ ?_
  intro T _ _ D
  exact stratum_universal_of_represents L T
    (fun J hJ => h₁ (max D₁ D₂) (le_max_left _ _) L T J hJ) D

#print axioms fixedHilbert_universal_of_affineNoetherian
#print axioms absoluteProjectiveHilbert_of_extension

end HodgeLean.Foundations.Library.Hilbert.AbsoluteProjectiveHilbertStepsProofs
