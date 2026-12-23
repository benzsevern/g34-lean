module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.GrassmannianHilbertClosedProofs
public import HodgeLean.Foundations.Library.Hilbert.GrassmannianHilbertClosedValuative
public import HodgeLean.Foundations.Library.Hilbert.GrassmannianHilbertLocus

/-! # Closedness of the Hilbert locus in the Grassmannian (H-hilb unit U5)

PAPER: weil-qsqrt3-v1.5.tex l.357 ("the standard argument with relative Hilbert schemes", citing
Voisin II §3.3.2 pp.90-94 and the proofs of Thms 7.19 and 8.26). Paper silent; standard source
Nitsure, FGA Explained ch.5 §5.6 (closedness via the valuative criterion: flat limits over a DVR),
and Hartshorne III Prop. 9.8 (flat limit of a family over a DVR), neither citation checked against
the text.

Statements (Mathlib's valuative criterion uses valuation rings, so the DVR of the sources is a
valuation ring `R` with fraction field `K` here):

* `valuationRing_flatLimit`: every closed subscheme of `ℙⁿ_K` is the generic fibre of a closed
  subscheme of `ℙⁿ_R` that is flat and of finite presentation over `R` (its scheme-theoretic
  closure);
* `valuationRing_hilbertPolynomial_of_generic`: a flat finitely presented closed subscheme of
  `ℙⁿ_R` has on every geometric fibre the Hilbert polynomial of its generic fibre;
* `fixedHilbert_grassmannianPoint_valuationRing`: in high degree, a flat family with Hilbert
  polynomial `P` over `Spec R` is the pullback of the evaluated kernel family along some map to the
  Grassmannian;
* `grassmannianHilbertLocus_valuativeExtension` (assembly, no proof of its own): in high degree
  a map `Spec R ⟶ Gr` whose generic point lands in a stratum has its whole family flat with
  polynomial `P`; the two maps to `Gr` that agree at the generic point are equal since `Gr` is
  separated, and agree there by U4's uniqueness over the field `K`;
* `grassmannianHilbertLocus_isClosed`: in high degree every stratum, the chosen locus included, is
  a closed subscheme of the Grassmannian.

Implication from the three statements, U4 (`grassmannianHilbertLocus_represents_affine`) and
`GrassmannianHilbertStratum.isClosedImmersion_of_extension`. Not claimed: closedness in low degree
(false in general: for pairs of plane conics the locus with polynomial `4` is open, not closed).
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

/-- Flat limit over a valuation ring: a closed subscheme of `ℙⁿ` over the fraction field `K` is the
generic fibre of a closed subscheme of `ℙⁿ` over `R` that is flat, of finite presentation,
quasi-compact and quasi-separated over `R` (the scheme-theoretic closure: torsion-free over a
valuation ring, hence flat; flat of finite type over a valuation ring, hence finitely presented).
Source: Hartshorne, Algebraic Geometry (Springer GTM 52, 1977), III Prop. 9.8 (flat limits over a
regular one-dimensional base), and Stacks Project (2026 online version), Tag 053E (flat finite type
algebras over a valuation ring are finitely presented), neither citation checked against the text.
-/
theorem valuationRing_flatLimit (n : ℕ) (R : Type) [CommRing R] [IsDomain R]
    [ValuationRing R] (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
    (s : Spec ↧R ⟶ Spec ↧ℂ)
    (J : (Product (degreeProjectiveSpace n)
      (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ s))).IdealSheafData) :
    ∃ J' : (Product (degreeProjectiveSpace n) (Over.mk s)).IdealSheafData,
      J'.comap (productMap (degreeProjectiveSpace n)
        (Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap R K))) :
          Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ s) ⟶ Over.mk s)) = J ∧
      Flat (J'.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom (Over.mk s).hom) ∧
      LocallyOfFinitePresentation
        (J'.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom (Over.mk s).hom) ∧
      QuasiCompact (J'.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom (Over.mk s).hom) ∧
      QuasiSeparated
        (J'.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom (Over.mk s).hom) :=
  GrassmannianHilbertClosedProofs.valuationRing_flatLimit_aux n R K s J

/-- The Hilbert polynomial is constant under the flat limit: a flat finitely presented closed
subscheme of `ℙⁿ` over a valuation ring has, on every geometric fibre, the Hilbert polynomial of its
generic fibre. Source: Hartshorne, Algebraic Geometry (Springer GTM 52, 1977), III Thm 9.9 (the
Hilbert polynomial is locally constant in a flat projective family), and Nitsure, Construction of
Hilbert and Quot Schemes, arXiv:math/0504590v1 (2005), §2 (Hilbert polynomials of flat families),
neither citation checked against the text. -/
theorem valuationRing_hilbertPolynomial_of_generic (n : ℕ) (P : Polynomial ℚ) (R : Type)
    [CommRing R] [IsDomain R] [ValuationRing R] (K : Type) [Field K] [Algebra R K]
    [IsFractionRing R K] (s : Spec ↧R ⟶ Spec ↧ℂ)
    (J : (Product (degreeProjectiveSpace n) (Over.mk s)).IdealSheafData)
    (hflat : Flat (J.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom (Over.mk s).hom))
    (hfp : LocallyOfFinitePresentation
      (J.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom (Over.mk s).hom))
    (hK : HasGeometricHilbertPolynomial (degreeProjectiveSpace n)
      (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ s)) (projectiveDegreeTwist n) P
      (J.comap (productMap (degreeProjectiveSpace n)
        (Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap R K))) :
          Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ s) ⟶ Over.mk s)))) :
    HasGeometricHilbertPolynomial (degreeProjectiveSpace n) (Over.mk s)
      (projectiveDegreeTwist n) P J :=
  GrassmannianHilbertClosedProofs.valuationRing_hilbertPolynomial_of_generic_aux n P R K s J
    hflat hfp hK

/-- The Grassmannian point of a flat family over a valuation ring: in high degree a flat family in
`ℙⁿ` with Hilbert polynomial `P` over `Spec R` is the pullback of the evaluated kernel family along
some map to the Grassmannian of rank-`⌊P(d)⌋₊` degree quotients. Source: Nitsure, Construction of
Hilbert and Quot Schemes, arXiv:math/0504590v1 (2005), §5 (the Grassmannian point of a flat family,
through Mumford-Castelnuovo regularity, §2), citation not checked against the text; FGA Explained
(AMS 2005), ch. 5 §5.5. -/
theorem fixedHilbert_grassmannianPoint_valuationRing (n : ℕ) (P : Polynomial ℚ) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ (R : Type) [CommRing R] [IsDomain R] [ValuationRing R]
      (s : Spec ↧R ⟶ Spec ↧ℂ) (J : (Product (degreeProjectiveSpace n) (Over.mk s)).IdealSheafData),
      IsFixedHilbertFamily (degreeProjectiveSpace n) (Over.mk s) (projectiveDegreeTwist n) P J →
      ∃ g : Over.mk s ⟶ projectiveDegreeGrassmannian n d ⌊P.eval (d : ℚ)⌋₊,
        (grassmannianUniversalDegreeIdeal n d ⌊P.eval (d : ℚ)⌋₊).comap
          (productMap (degreeProjectiveSpace n) g) = J :=
  GrassmannianHilbertClosedProofs.fixedHilbert_grassmannianPoint_valuationRing_aux n P

/-- In high degree every stratum has the valuative extension property: for a valuation ring `R` over
`ℂ` with fraction field `K`, a map `Spec R ⟶ Gr` whose kernel family is flat with polynomial `P` at
the generic point has its kernel family flat with polynomial `P` over all of `Spec R`. Source:
Nitsure, Construction of Hilbert and Quot Schemes, arXiv:math/0504590v1 (2005), §5 (closedness of
the Hilbert scheme in the Grassmannian by the valuative criterion), and Hartshorne, Algebraic
Geometry (Springer GTM 52, 1977), III Prop. 9.8, neither citation checked against the text. -/
theorem grassmannianHilbertLocus_valuativeExtension (n : ℕ) (P : Polynomial ℚ) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ (_L : GrassmannianHilbertStratum n d ⌊P.eval (d : ℚ)⌋₊ P)
      (R : Type) [CommRing R] [IsDomain R] [ValuationRing R] (K : Type) [Field K]
      [Algebra R K] [IsFractionRing R K] (s : Spec ↧R ⟶ Spec ↧ℂ)
      (g : Over.mk s ⟶ projectiveDegreeGrassmannian n d ⌊P.eval (d : ℚ)⌋₊),
      IsFixedHilbertFamily (degreeProjectiveSpace n)
        (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ s)) (projectiveDegreeTwist n) P
        ((grassmannianUniversalDegreeIdeal n d ⌊P.eval (d : ℚ)⌋₊).comap
          (productMap (degreeProjectiveSpace n)
          ((Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap R K))) :
            Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ s) ⟶ Over.mk s) ≫ g))) →
      IsFixedHilbertFamily (degreeProjectiveSpace n) (Over.mk s) (projectiveDegreeTwist n) P
        ((grassmannianUniversalDegreeIdeal n d ⌊P.eval (d : ℚ)⌋₊).comap
          (productMap (degreeProjectiveSpace n) g)) := by
  obtain ⟨D₁, h₁⟩ := grassmannianHilbertLocus_represents_affine n P
  obtain ⟨D₂, h₂⟩ := fixedHilbert_grassmannianPoint_valuationRing n P
  refine ⟨max D₁ D₂, fun d hd L R _ _ _ K _ _ _ s g hK => ?_⟩
  have hd₁ : d ≥ D₁ := le_trans (le_max_left _ _) hd
  have hd₂ : d ≥ D₂ := le_trans (le_max_right _ _) hd
  obtain ⟨J', hJ'c, hflat, hlfp, hqc, hqs⟩ := valuationRing_flatLimit n R K s
    ((grassmannianUniversalDegreeIdeal n d ⌊P.eval (d : ℚ)⌋₊).comap
      (productMap (degreeProjectiveSpace n)
        ((Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap R K))) :
          Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ s) ⟶ Over.mk s) ≫ g)))
  have hpoly := valuationRing_hilbertPolynomial_of_generic n P R K s J' hflat hlfp
    (by rw [hJ'c]; exact hK.2.2.2.2)
  have hJ' : IsFixedHilbertFamily (degreeProjectiveSpace n) (Over.mk s)
      (projectiveDegreeTwist n) P J' :=
    ⟨hflat, hlfp, hqc, hqs, hpoly⟩
  obtain ⟨g', hg'⟩ := h₂ d hd₂ R s J' hJ'
  have hcomap : (grassmannianUniversalDegreeIdeal n d ⌊P.eval (d : ℚ)⌋₊).comap
      (productMap (degreeProjectiveSpace n)
        ((Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap R K))) :
          Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ s) ⟶ Over.mk s) ≫ g')) =
      (grassmannianUniversalDegreeIdeal n d ⌊P.eval (d : ℚ)⌋₊).comap
      (productMap (degreeProjectiveSpace n)
        ((Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap R K))) :
          Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ s) ⟶ Over.mk s) ≫ g)) := by
    rw [HodgeLean.Foundations.Curves.Picard.Families.productMap_comp,
      Scheme.IdealSheafData.comap_comp, hg', hJ'c]
  haveI : IsAffine (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ s)).left :=
    inferInstanceAs (IsAffine (Spec ↧K))
  haveI : IsLocallyNoetherian
      (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ s)).left :=
    inferInstanceAs (IsLocallyNoetherian (Spec ↧K))
  have hfac : ∀ g'' : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ s) ⟶
      projectiveDegreeGrassmannian n d ⌊P.eval (d : ℚ)⌋₊,
      IsFixedHilbertFamily (degreeProjectiveSpace n)
        (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ s)) (projectiveDegreeTwist n) P
        ((grassmannianUniversalDegreeIdeal n d ⌊P.eval (d : ℚ)⌋₊).comap
          (productMap (degreeProjectiveSpace n) g'')) →
      ∃ h : (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ s)).left ⟶ L.I.subscheme,
        h ≫ L.immersion = g''.left := fun g'' hg'' => by
    obtain ⟨h, hh, -⟩ := (L.factor_iff _ g'').2 hg''
    exact ⟨h, hh⟩
  obtain ⟨g₀, -, huniq⟩ := h₁ d hd₁ L _ _ hK
  have heq : (Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap R K))) :
        Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ s) ⟶ Over.mk s) ≫ g' =
      (Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap R K))) :
        Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ s) ⟶ Over.mk s) ≫ g :=
    by
      have hK' : IsFixedHilbertFamily (degreeProjectiveSpace n)
          (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ s)) (projectiveDegreeTwist n) P
          ((grassmannianUniversalDegreeIdeal n d ⌊P.eval (d : ℚ)⌋₊).comap
            (productMap (degreeProjectiveSpace n)
            ((Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap R K))) :
              Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ s) ⟶ Over.mk s) ≫ g'))) := by
        rw [hcomap]
        exact hK
      exact (huniq _ ⟨hfac _ hK', hcomap⟩).trans (huniq _ ⟨hfac _ hK, rfl⟩).symm
  have hleft : g'.left = g.left := by
    haveI := f5_grassmannianOver_projective ⌊P.eval (d : ℚ)⌋₊ (projectiveDegreeRank n d)
      (Spec ↧ℂ) f5_complexStructure
    have hu : ValuativeCriterion.Uniqueness
        (projectiveDegreeGrassmannian n d ⌊P.eval (d : ℚ)⌋₊).hom :=
      IsSeparated.valuativeCriterion (f := (projectiveDegreeGrassmannian n d ⌊P.eval (d : ℚ)⌋₊).hom)
    let S : ValuativeCommSq (projectiveDegreeGrassmannian n d ⌊P.eval (d : ℚ)⌋₊).hom :=
      { R := R, K := K, i₁ := Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ g.left, i₂ := s,
        commSq := ⟨by rw [Category.assoc, Over.w g]; rfl⟩ }
    haveI := hu S
    have hl : Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ g'.left =
        Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ g.left := by
      have := congrArg (fun f => f.left) heq
      simpa using this
    let l₁ : S.commSq.LiftStruct := { l := g.left, fac_left := rfl, fac_right := Over.w g }
    let l₂ : S.commSq.LiftStruct := { l := g'.left, fac_left := hl, fac_right := Over.w g' }
    exact congrArg CommSq.LiftStruct.l (Subsingleton.elim l₂ l₁)
  have hg : g' = g := Over.OverMorphism.ext hleft
  rw [← hg, hg']
  exact hJ'

/-- In high degree every flattening stratum of the evaluated kernel family for `P`, the chosen
Hilbert locus included, is a closed subscheme of the Grassmannian: its immersion is a closed
immersion.
Source: Nitsure, Construction of Hilbert and Quot Schemes, arXiv:math/0504590v1 (2005), §5 (the
Hilbert scheme is a closed subscheme of the Grassmannian), and FGA Explained (AMS 2005), ch. 5
§5.6, neither citation checked against the text. -/
theorem grassmannianHilbertLocus_isClosed (n : ℕ) (P : Polynomial ℚ) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ L : GrassmannianHilbertStratum n d ⌊P.eval (d : ℚ)⌋₊ P,
      IsClosedImmersion L.immersion := by
  obtain ⟨D, hD⟩ := grassmannianHilbertLocus_valuativeExtension n P
  exact ⟨D, fun d hd L => L.isClosedImmersion_of_extension (hD d hd L)⟩

example (n : ℕ) (P : Polynomial ℚ) :
    ∃ D : ℕ, ∀ d ≥ D, IsClosedImmersion (grassmannianHilbertLocus n d ⌊P.eval (d : ℚ)⌋₊ P).immersion := by
  obtain ⟨D, hD⟩ := grassmannianHilbertLocus_isClosed n P
  exact ⟨D, fun d hd => hD d hd _⟩

#print axioms valuationRing_flatLimit
#print axioms valuationRing_hilbertPolynomial_of_generic
#print axioms fixedHilbert_grassmannianPoint_valuationRing
#print axioms grassmannianHilbertLocus_valuativeExtension
#print axioms grassmannianHilbertLocus_isClosed

end HodgeLean.Foundations.Library.Hilbert
