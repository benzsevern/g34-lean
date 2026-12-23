module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.FlatHilbertFamilyInputs
public import HodgeLean.Foundations.Library.Hilbert.FlatLimitInputs
public import HodgeLean.Foundations.Curves.Picard.Families.PullbackHelpers
public import HodgeLean.Foundations.Library.Hilbert.GrassmannianHilbertLocus

/-! # Proofs for closedness of the Hilbert locus (H-hilb unit U5)

PAPER: weil-qsqrt3-v1.5.tex l.357 ("the standard argument with relative Hilbert schemes", citing
Voisin II §3.3.2 pp.90-94). Paper silent; standard source Nitsure, FGA Explained ch.5
§5.6 (closedness via the valuative criterion: flat limits over a DVR), and Hartshorne III
Prop. 9.8 (flat limit of a family over a DVR), neither citation checked against the text.

Three bodies, one unit each: the flat limit over a valuation ring, constancy of the Hilbert
polynomial under it, and the Grassmannian point of a flat family over a valuation ring. The first
is the scheme-theoretic image of the generic family in `ℙⁿ_R`, through the three inputs of
`FlatLimitInputs`; the second is `hasGeometricHilbertPolynomial_of_connected` on the connected
`Spec R`; the third is U4's `grassmannianHilbertLocus_represents_affine` after
`isFixedHilbertFamily_noetherianApproximation`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

namespace GrassmannianHilbertClosedProofs

/-- Proof of `valuationRing_flatLimit`. -/
theorem valuationRing_flatLimit_aux (n : ℕ) (R : Type) [CommRing R] [IsDomain R]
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
        (J'.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom (Over.mk s).hom) := by
  -- the flat limit is the scheme-theoretic image of `J` in `ℙⁿ_R`
  let φ : Spec ↧K ⟶ Spec ↧R := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let t : Over.mk (φ ≫ s) ⟶ Over.mk s := Over.homMk φ
  let g := productMap (degreeProjectiveSpace n) t
  have hgpb : IsPullback g (pullback.snd (degreeProjectiveSpace n).hom (Over.mk (φ ≫ s)).hom)
      (pullback.snd (degreeProjectiveSpace n).hom (Over.mk s).hom) φ :=
    HodgeLean.Foundations.Curves.Picard.Families.productMap_isPullback _ t
  haveI hφflat : Flat φ := by
    rw [Flat.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.flat_algebraMap_iff]
    exact IsLocalization.flat K (nonZeroDivisors R)
  haveI : Epi (CommRingCat.ofHom (algebraMap R K)) := IsLocalization.epi (nonZeroDivisors R) K
  haveI : Scheme.Spec.IsRightAdjoint := ΓSpec.adjunction.isRightAdjoint
  haveI hφmono : Mono φ := Scheme.Spec.map_mono (CommRingCat.ofHom (algebraMap R K)).op
  haveI : Flat g := MorphismProperty.of_isPullback (P := @Flat) hgpb.flip hφflat
  haveI : Mono g :=
    MorphismProperty.of_isPullback (P := MorphismProperty.monomorphisms Scheme) hgpb.flip hφmono
  haveI : IsAffineHom g := MorphismProperty.of_isPullback (P := @IsAffineHom) hgpb.flip
    (inferInstanceAs (IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap R K)))))
  haveI : IsProper (degreeProjectiveSpace n).hom := inferInstanceAs (IsProper (ProjSpace.π ℂ n))
  let f := J.subschemeι ≫ g
  have hJ' : (J.map g).comap g = J := by
    change f.ker.comap g = J
    rw [← ker_pullback_snd_of_flat f g]
    let e : J.subscheme ⟶ pullback f g := pullback.lift (𝟙 _) J.subschemeι (by simp [f])
    have he : e ≫ pullback.fst f g = 𝟙 _ := pullback.lift_fst _ _ _
    haveI : IsSplitEpi (pullback.fst f g) := IsSplitEpi.mk' ⟨e, he⟩
    haveI : IsIso (pullback.fst f g) := isIso_of_mono_of_isSplitEpi _
    haveI : IsIso (e ≫ pullback.fst f g) := by rw [he]; infer_instance
    haveI : IsIso e := IsIso.of_isIso_comp_right e (pullback.fst f g)
    rw [← Scheme.Hom.ker_comp_of_isIso e, pullback.lift_snd, J.ker_subschemeι]
  haveI : Subsingleton (Over.mk (φ ≫ s)).left := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  haveI : IsIntegral (Over.mk (φ ≫ s)).left := inferInstanceAs (IsIntegral (Spec ↧K))
  have hXflat : Flat (f ≫ pullback.snd (degreeProjectiveSpace n).hom (Over.mk s).hom) := by
    have hw : f ≫ pullback.snd (degreeProjectiveSpace n).hom (Over.mk s).hom =
        (J.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom (Over.mk (φ ≫ s)).hom) ≫
          φ := by
      simp only [f, Category.assoc, hgpb.w]
    rw [hw]
    infer_instance
  have hflat : Flat ((J.map g).subschemeι ≫
      pullback.snd (degreeProjectiveSpace n).hom (Over.mk s).hom) :=
    flat_ker_subschemeι_of_valuationRing R
      (pullback.snd (degreeProjectiveSpace n).hom (Over.mk s).hom) f hXflat
  refine ⟨J.map g, hJ', hflat, ?_, inferInstance, inferInstance⟩
  exact locallyOfFinitePresentation_of_flat_of_valuationRing R _

/-- Proof of `valuationRing_hilbertPolynomial_of_generic`. -/
theorem valuationRing_hilbertPolynomial_of_generic_aux (n : ℕ) (P : Polynomial ℚ) (R : Type)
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
      (projectiveDegreeTwist n) P J := by
  haveI : ConnectedSpace (Over.mk s).left := inferInstanceAs (ConnectedSpace (Spec ↧R))
  haveI : Nonempty (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ s)).left :=
    inferInstanceAs (Nonempty (Spec ↧K))
  exact hasGeometricHilbertPolynomial_of_connected n P (Over.mk s) J hflat hfp _ _ hK

/-- Proof of `fixedHilbert_grassmannianPoint_valuationRing`. -/
theorem fixedHilbert_grassmannianPoint_valuationRing_aux (n : ℕ) (P : Polynomial ℚ) :
    ∃ D : ℕ, ∀ d ≥ D, ∀ (R : Type) [CommRing R] [IsDomain R] [ValuationRing R]
      (s : Spec ↧R ⟶ Spec ↧ℂ) (J : (Product (degreeProjectiveSpace n) (Over.mk s)).IdealSheafData),
      IsFixedHilbertFamily (degreeProjectiveSpace n) (Over.mk s) (projectiveDegreeTwist n) P J →
      ∃ g : Over.mk s ⟶ projectiveDegreeGrassmannian n d ⌊P.eval (d : ℚ)⌋₊,
        (grassmannianUniversalDegreeIdeal n d ⌊P.eval (d : ℚ)⌋₊).comap
          (productMap (degreeProjectiveSpace n) g) = J := by
  obtain ⟨D, hD⟩ := grassmannianHilbertLocus_represents_affine n P
  refine ⟨D, fun d hd R _ _ _ s J hJ => ?_⟩
  haveI : IsAffine (Over.mk s).left := inferInstanceAs (IsAffine (Spec ↧R))
  have happrox := isFixedHilbertFamily_noetherianApproximation n P (Over.mk s) J hJ
  obtain ⟨T₀, hA, hN, f, J₀, hJ₀, hc⟩ := happrox
  have hrep := hD d hd (grassmannianHilbertLocus n d ⌊P.eval (d : ℚ)⌋₊ P) T₀ J₀ hJ₀
  obtain ⟨g₀, ⟨-, hg₀⟩, -⟩ := hrep
  refine ⟨f ≫ g₀, ?_⟩
  rw [HodgeLean.Foundations.Curves.Picard.Families.productMap_comp,
    Scheme.IdealSheafData.comap_comp, hg₀, hc]

end GrassmannianHilbertClosedProofs

end HodgeLean.Foundations.Library.Hilbert
