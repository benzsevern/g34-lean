module
-- shake: keep-all

public import HodgeLean.Foundations.Library.Hilbert.FlatHilbertFamilyInputsProofs
public import HodgeLean.Foundations.Library.Hilbert.NoetherianApproximation
import HodgeLean.Foundations.Program.G32Native.PolynomialProjProjective

/-! # Two general inputs on flat Hilbert families in `ℙⁿ` (H-hilb unit U5)

The paper (weil-qsqrt3-v1.5.tex l.357) is silent; standard sources Hartshorne III Thm 9.9
and EGA IV₃ §8, §11.2, neither citation checked against the text.

* `hasGeometricHilbertPolynomial_of_connected`: a flat finitely presented closed subscheme of
  `ℙⁿ_T` over a connected base `T` has the Hilbert polynomial `P` on every geometric fibre once its
  pullback along some map from a nonempty scheme has it;
* `isFixedHilbertFamily_noetherianApproximation`: a flat family in `ℙⁿ` with Hilbert polynomial `P`
  over an affine base is pulled back from a flat family with polynomial `P` over an affine locally
  Noetherian base.

These carry the U5 bodies V2 and V3 (`GrassmannianHilbertClosedProofs`) from U4, which works over
affine locally Noetherian bases only.

The second input is derived here from the general Noetherian
approximation `embeddedFlat_noetherianApproximation` and from
`isFixedHilbertFamily_polynomialStratum`: a flat finitely presented family over an affine locally
Noetherian base whose pullback to `T` has polynomial `P` has polynomial `P` over the scheme-theoretic
image of `T`, by the first input on each connected component of that image.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeLean.Foundations.Algebraic
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)

namespace HodgeLean.Foundations.Library.Hilbert

/-- The geometric Hilbert polynomial of a flat finitely presented closed subscheme of `ℙⁿ` is
constant over a connected base: if the pullback along some map from a nonempty scheme has polynomial
`P` on its geometric fibres, so has the family on all of its geometric fibres. Source: Hartshorne,
Algebraic Geometry (Springer GTM 52, 1977), III Thm 9.9 (Noetherian base), and EGA IV₃ (Publ. IHÉS
28, 1966), §8.9 and §11.2.6 (reduction to a Noetherian base), citation not checked against the text.
-/
theorem hasGeometricHilbertPolynomial_of_connected (n : ℕ) (P : Polynomial ℚ)
    (T : Over (Spec ↧ℂ)) [ConnectedSpace T.left]
    (J : (Product (degreeProjectiveSpace n) T).IdealSheafData)
    (hflat : Flat (J.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom T.hom))
    (hfp : LocallyOfFinitePresentation
      (J.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom T.hom))
    (T' : Over (Spec ↧ℂ)) [Nonempty T'.left] (t : T' ⟶ T)
    (h' : HasGeometricHilbertPolynomial (degreeProjectiveSpace n) T' (projectiveDegreeTwist n) P
      (J.comap (productMap (degreeProjectiveSpace n) t))) :
    HasGeometricHilbertPolynomial (degreeProjectiveSpace n) T (projectiveDegreeTwist n) P J :=
  FlatHilbertFamilyInputsProofs.hasGeometricHilbertPolynomial_of_connected_aux n P T J hflat hfp
    T' t h'

/-- Restriction of a flat finitely presented family in `ℙⁿ` over an affine locally Noetherian base
`S` to a polynomial stratum: if its pullback along `f : T ⟶ S`, `T` affine, has geometric Hilbert
polynomial `P`, then `f` factors through an affine locally Noetherian `S'` over which the family is
a fixed Hilbert family with polynomial `P`. Here `S'` is the scheme-theoretic image of `f`; each of
its connected components is open and meets the image of `T`, so the first input applies on it.
Source: Hartshorne, Algebraic Geometry (Springer GTM 52, 1977), III Thm 9.9 (the Hilbert polynomial
is locally constant in a flat projective family over a Noetherian base), and Stacks Project (2026),
§29.6 (the scheme-theoretic image of a quasi-compact morphism contains its image densely), citation
not checked against the text. -/
theorem isFixedHilbertFamily_polynomialStratum (n : ℕ) (P : Polynomial ℚ)
    {S T : Over (Spec ↧ℂ)} [IsAffine S.left] [IsLocallyNoetherian S.left] [IsAffine T.left]
    (f : T ⟶ S) (I : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (hflat : Flat (I.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom S.hom))
    (hfp : LocallyOfFinitePresentation
      (I.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom S.hom))
    (hT : HasGeometricHilbertPolynomial (degreeProjectiveSpace n) T (projectiveDegreeTwist n) P
      (I.comap (productMap (degreeProjectiveSpace n) f))) :
    ∃ (S' : Over (Spec ↧ℂ)) (_ : IsAffine S'.left) (_ : IsLocallyNoetherian S'.left)
      (f' : T ⟶ S') (h : S' ⟶ S), f' ≫ h = f ∧
        IsFixedHilbertFamily (degreeProjectiveSpace n) S' (projectiveDegreeTwist n) P
          (I.comap (productMap (degreeProjectiveSpace n) h)) := by
  classical
  have : IsProjective (degreeProjectiveSpace n).hom :=
    HodgeLean.Foundations.Program.g32l4_polynomialProj_isProjective ℂ n
  have : IsProper (degreeProjectiveSpace n).hom := IsProjective.isProper
  have : IsAffine f.left.image := isAffine_of_isAffineHom f.left.imageι
  have : IsLocallyNoetherian f.left.image :=
    LocallyOfFiniteType.isLocallyNoetherian f.left.imageι
  have : IsNoetherian f.left.image := {}
  let S' : Over (Spec ↧ℂ) := Over.mk (f.left.imageι ≫ S.hom)
  let h : S' ⟶ S := Over.homMk f.left.imageι rfl
  let f' : T ⟶ S' := Over.homMk f.left.toImage (by
    change f.left.toImage ≫ f.left.imageι ≫ S.hom = T.hom
    rw [Scheme.Hom.toImage_imageι_assoc]
    exact Over.w f)
  have hf : f' ≫ h = f := Over.OverMorphism.ext f.left.toImage_imageι
  have sq := HodgeLean.Foundations.Curves.Picard.Families.ideal_parameter_square
    (degreeProjectiveSpace n) h I
  have hflat' := MorphismProperty.of_isPullback (P := @Flat) sq hflat
  have hfp' := MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) sq hfp
  refine ⟨S', (inferInstance : IsAffine f.left.image),
    (inferInstance : IsLocallyNoetherian f.left.image), f', h, hf,
    hflat', hfp', inferInstance, inferInstance, ?_⟩
  intro K _ _ s t
  obtain ⟨pt⟩ : Nonempty (Spec (CommRingCat.of K)) := inferInstance
  let x : f.left.image := t.left pt
  let U : f.left.image.Opens :=
    ⟨connectedComponent x, isOpen_connectedComponent_of_noetherianSpace x⟩
  have hrange : Set.range t.left ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    rw [Subsingleton.elim (α := Spec (CommRingCat.of K)) y pt]
    exact mem_connectedComponent
  let TC : Over (Spec ↧ℂ) := Over.mk (U.ι ≫ f.left.imageι ≫ S.hom)
  let ιC : TC ⟶ S' := Over.homMk U.ι rfl
  let tC : Over.mk s ⟶ TC := Over.homMk (IsOpenImmersion.lift U.ι t.left hrange) (by
    change IsOpenImmersion.lift U.ι t.left hrange ≫ U.ι ≫ f.left.imageι ≫ S.hom = s
    rw [IsOpenImmersion.lift_fac_assoc]
    exact Over.w t)
  have htC : tC ≫ ιC = t := Over.OverMorphism.ext (IsOpenImmersion.lift_fac U.ι t.left hrange)
  have : ConnectedSpace TC.left :=
    isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  have sqC := HodgeLean.Foundations.Curves.Picard.Families.ideal_parameter_square
    (degreeProjectiveSpace n) ιC (I.comap (productMap (degreeProjectiveSpace n) h))
  have hflatC := MorphismProperty.of_isPullback (P := @Flat) sqC hflat'
  have hfpC := MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) sqC hfp'
  let V : T.left.Opens := f.left.toImage ⁻¹ᵁ U
  let TV : Over (Spec ↧ℂ) := Over.mk (V.ι ≫ T.hom)
  let Vι : TV ⟶ T := Over.homMk V.ι rfl
  let tV : TV ⟶ TC := Over.homMk (f.left.toImage ∣_ U) (by
    change (f.left.toImage ∣_ U) ≫ U.ι ≫ f.left.imageι ≫ S.hom = V.ι ≫ T.hom
    rw [morphismRestrict_ι_assoc, Scheme.Hom.toImage_imageι_assoc, Over.w f])
  have : Nonempty TV.left := by
    obtain ⟨a, ha⟩ := f.left.toImage.denseRange.exists_mem_open U.isOpen
      ⟨x, mem_connectedComponent⟩
    exact ⟨⟨a, ha⟩⟩
  have heq : (tV ≫ ιC) ≫ h = Vι ≫ f := by
    apply Over.OverMorphism.ext
    change ((f.left.toImage ∣_ U) ≫ U.ι) ≫ f.left.imageι = V.ι ≫ f.left
    rw [morphismRestrict_ι, Category.assoc, Scheme.Hom.toImage_imageι]
  have h' : HasGeometricHilbertPolynomial (degreeProjectiveSpace n) TV (projectiveDegreeTwist n) P
      (((I.comap (productMap (degreeProjectiveSpace n) h)).comap
        (productMap (degreeProjectiveSpace n) ιC)).comap (productMap (degreeProjectiveSpace n) tV)) := by
    rw [← HodgeLean.Foundations.Curves.Picard.Families.ideal_pullback_comp,
      ← HodgeLean.Foundations.Curves.Picard.Families.ideal_pullback_comp, heq,
      HodgeLean.Foundations.Curves.Picard.Families.ideal_pullback_comp]
    exact hasGeometricHilbertPolynomial_comap Vι hT
  have hC := hasGeometricHilbertPolynomial_of_connected n P TC
    ((I.comap (productMap (degreeProjectiveSpace n) h)).comap
      (productMap (degreeProjectiveSpace n) ιC)) hflatC hfpC TV tV h'
  have htest := hC K s tC
  dsimp only at htest ⊢
  rw [← HodgeLean.Foundations.Curves.Picard.Families.ideal_pullback_comp, htC] at htest
  exact htest

#print axioms isFixedHilbertFamily_polynomialStratum

/-- Noetherian approximation of a flat family with fixed Hilbert polynomial: over an affine base
`T` such a family in `ℙⁿ` is the pullback, along a map `T ⟶ T₀`, of a flat family in `ℙⁿ` with the
same polynomial over an affine locally Noetherian base `T₀`.
Source: EGA IV₃ (Publ. IHÉS 28, 1966), Thm 8.8.2, Thm 8.10.5 and Thm 11.2.6 (descent of finitely
presented closed subschemes and of flatness to a finitely generated subalgebra), and Hartshorne,
Algebraic Geometry (Springer GTM 52, 1977), III Thm 9.9 (the locus with polynomial `P` is open and
closed), citation not checked against the text. -/
theorem isFixedHilbertFamily_noetherianApproximation (n : ℕ) (P : Polynomial ℚ)
    (T : Over (Spec ↧ℂ)) [IsAffine T.left]
    (J : (Product (degreeProjectiveSpace n) T).IdealSheafData)
    (hJ : IsFixedHilbertFamily (degreeProjectiveSpace n) T (projectiveDegreeTwist n) P J) :
    ∃ (T₀ : Over (Spec ↧ℂ)) (_ : IsAffine T₀.left) (_ : IsLocallyNoetherian T₀.left)
      (f : T ⟶ T₀) (J₀ : (Product (degreeProjectiveSpace n) T₀).IdealSheafData),
      IsFixedHilbertFamily (degreeProjectiveSpace n) T₀ (projectiveDegreeTwist n) P J₀ ∧
        J₀.comap (productMap (degreeProjectiveSpace n) f) = J := by
  obtain ⟨hflat, hfp, hqc, hqs, hpoly⟩ := hJ
  obtain ⟨S, aS, nS, g, I, hIflat, hIfp, hIJ⟩ :=
    embeddedFlat_noetherianApproximation n T J hflat hfp hqc hqs
  let _ := aS
  let _ := nS
  have hT : HasGeometricHilbertPolynomial (degreeProjectiveSpace n) T (projectiveDegreeTwist n) P
      (I.comap (productMap (degreeProjectiveSpace n) g)) := by
    rw [hIJ]
    exact hpoly
  obtain ⟨S', aS', nS', f', h, hfh, hfix⟩ :=
    isFixedHilbertFamily_polynomialStratum n P g I hIflat hIfp hT
  refine ⟨S', aS', nS', f', I.comap (productMap (degreeProjectiveSpace n) h), hfix, ?_⟩
  rw [← HodgeLean.Foundations.Curves.Picard.Families.ideal_pullback_comp, hfh, hIJ]

#print axioms hasGeometricHilbertPolynomial_of_connected
#print axioms isFixedHilbertFamily_noetherianApproximation

end HodgeLean.Foundations.Library.Hilbert
