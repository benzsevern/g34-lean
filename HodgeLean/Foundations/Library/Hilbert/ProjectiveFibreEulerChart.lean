module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFibreEulerAffine
public import HodgeLean.Foundations.Library.BaseChange.FibreEulerConstancyDefs

import HodgeLean.Foundations.Library.Hilbert.HilbertCohomologyInputs
import HodgeLean.Foundations.Library.Hilbert.HilbertCohomologyInputsChecks
import HodgeLean.Foundations.Curves.Picard.Families.PullbackHelpers
import HodgeLean.Foundations.Library.BaseChange.ProjectivePullbackSnd
import HodgeLean.Foundations.Program.G32Native.PolynomialProjProjective
import HodgeLean.Foundations.Program.SchoenSelectedGeometryProjectiveSubscheme

/-! # Fibre Euler values on an affine chart of the base

The affine-chart statement from the two affine-base statements of
`ProjectiveFibreEulerAffine`. Over an affine locally Noetherian base with a flat embedded family,
the family is projective over the spectrum of the Noetherian ring of global sections and the
degree twist is coherent with flat sections on affine opens
(`hilbertFamily_projective_noetherian`, `invertibleTwist_flatSections`), so the field-point
statement gives one locally constant Euler value, and the fibre transport moves it to the fibre of
the embedded family at every field point. An affine open of a locally Noetherian base is such a
base, and the residue point of the base factors through it, with the comap of the ideal along the
composite equal to the comap along the chart (`ideal_pullback_comp`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules (sectionModuleOverBase)
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)
open HodgeLean.Foundations.Library.BaseChange.FibreEulerConstancy (HasOrderedCechEulerValue)

namespace HodgeLean.Foundations.Library.Hilbert.ProjectiveFibreEulerChart

/-- Fibre Euler values of a comap of the ideal along a base change are those of the ideal at the composite point.
Source: Hartshorne, Algebraic Geometry (1977), Chapter II, Theorem 3.3 (fibred products and their transitivity),
citation not checked against the text. -/
theorem projectiveFibreEulerValue_comap (n : ℕ) {T T' : Over (Spec ↧ℂ)}
    (J : (Product (degreeProjectiveSpace n) T).IdealSheafData) (g : T' ⟶ T)
    (K : Type) [Field K] {s : Spec (CommRingCat.of K) ⟶ Spec ↧ℂ} (u : Over.mk s ⟶ T')
    (d : ℕ) (χ : ℤ) :
    projectiveFibreEulerValue n (J.comap (productMap (degreeProjectiveSpace n) g)) K u d χ ↔
      projectiveFibreEulerValue n J K (u ≫ g) d χ := by
  dsimp only [projectiveFibreEulerValue]
  rw [HodgeLean.Foundations.Curves.Picard.Families.ideal_pullback_comp]

/-- Over an affine locally Noetherian base with a flat embedded family, one locally constant
function on the base gives the Euler value of the degree twist on the fibre at every field point,
at the image of the point.
Source: Stacks Project (2026), Lemma 36.30.1 (Tag 0A1H) and Lemma 30.2.6 (Tag 01XD). -/
theorem affineFieldPoints (n d : ℕ) (T : Over (Spec ↧ℂ)) [IsAffine T.left]
    [IsLocallyNoetherian T.left] (J : (Product (degreeProjectiveSpace n) T).IdealSheafData)
    (hflat : Flat (J.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom T.hom)) :
    ∃ χ : T.left → ℤ, IsLocallyConstant χ ∧
      ∀ (K : Type) [Field K] {s : Spec (CommRingCat.of K) ⟶ Spec ↧ℂ} (t : Over.mk s ⟶ T),
        projectiveFibreEulerValue n J K t d (χ (t.left (IsLocalRing.closedPoint K))) := by
  obtain ⟨hnoeth, hproj⟩ := hilbertFamily_projective_noetherian n T
  have := hnoeth
  have : IsProjective (pullback.snd (degreeProjectiveSpace n).hom T.hom ≫ T.left.isoSpec.hom) :=
    hproj
  have hprojf : IsProjective (J.subschemeι ≫
      pullback.snd (degreeProjectiveSpace n).hom T.hom ≫ T.left.isoSpec.hom) :=
    HodgeLean.Foundations.Program.s0_projective_comp_closedImmersion _ _
  have hflatf : Flat (J.subschemeι ≫
      pullback.snd (degreeProjectiveSpace n).hom T.hom ≫ T.left.isoSpec.hom) := by
    rw [← Category.assoc]
    have := hflat
    infer_instance
  obtain ⟨⟨hMq, hMf, hMflat⟩, -⟩ := invertibleTwist_flatSections (R := Γ(T.left, ⊤))
    (J.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom T.hom ≫ T.left.isoSpec.hom)
    (J.subschemeι ≫ pullback.fst (degreeProjectiveSpace n).hom T.hom)
    (ProjSpace.isInvertible_twistingSheaf ℂ n) d (𝟙 _) inferInstance
  have := hMq
  have := hMf
  obtain ⟨χR, hχR, hval⟩ := projectiveFibreEuler_fieldPointsOnSpec
    (J.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom T.hom ≫ T.left.isoSpec.hom)
    ((Scheme.Modules.pullback (J.subschemeι ≫ pullback.fst (degreeProjectiveSpace n).hom T.hom)).obj
      (projectiveDegreeTwist n d)) hMflat
  refine ⟨fun y => χR (T.left.isoSpec.hom y), hχR.comp_continuous T.left.isoSpec.hom.continuous,
    ?_⟩
  intro K _ s t
  let : Algebra Γ(T.left, ⊤) K := (Spec.preimage (t.left ≫ T.left.isoSpec.hom)).hom.toAlgebra
  have hg : Scheme.TwoAffineOpenCover.specMap Γ(T.left, ⊤) K = t.left ≫ T.left.isoSpec.hom :=
    Spec.map_preimage (t.left ≫ T.left.isoSpec.hom)
  have hpt : PrimeSpectrum.comap (algebraMap Γ(T.left, ⊤) K) (IsLocalRing.closedPoint K) =
      T.left.isoSpec.hom (t.left (IsLocalRing.closedPoint K)) := by
    have h := congrArg (fun φ : Spec (CommRingCat.of K) ⟶ Spec Γ(T.left, ⊤) =>
      φ (IsLocalRing.closedPoint K)) hg
    exact h
  have h1 := hval K
  rw [hg, hpt] at h1
  exact projectiveFibreEuler_affineFibreTransport n d T J K t _ h1

/-- The affine-chart statement from the two affine-base statements: on an affine open of a
locally Noetherian base with a flat family, a locally constant Euler value of the degree twist on
residue fibres.
Source: Stacks Project (2026), Lemma 36.30.1 (Tag 0A1H), through the affine open's ring of
sections. -/
theorem affineChart (n d : ℕ) (S : Over (Spec ↧ℂ)) [IsLocallyNoetherian S.left]
    (I : (Product (degreeProjectiveSpace n) S).IdealSheafData)
    (hflat : Flat (I.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom S.hom))
    (W : S.left.Opens) (hW : IsAffineOpen W) :
    ∃ χ : W → ℤ, IsLocallyConstant χ ∧ ∀ x : W,
      projectiveFibreEulerValue n I (S.left.residueField x.1)
        (Over.homMk (S.left.fromSpecResidueField x.1) rfl :
          Over.mk (S.left.fromSpecResidueField x.1 ≫ S.hom) ⟶ S) d (χ x) := by
  let TW : Over (Spec ↧ℂ) := Over.mk (W.ι ≫ S.hom)
  have : IsAffine TW.left := hW
  have : IsLocallyNoetherian TW.left := inferInstanceAs (IsLocallyNoetherian W.toScheme)
  let ιW : TW ⟶ S := Over.homMk W.ι rfl
  have sq := HodgeLean.Foundations.Curves.Picard.Families.ideal_parameter_square
    (degreeProjectiveSpace n) ιW I
  have hflatW := MorphismProperty.of_isPullback (P := @Flat) sq hflat
  obtain ⟨χW, hχW, hval⟩ :=
    affineFieldPoints n d TW (I.comap (productMap (degreeProjectiveSpace n) ιW)) hflatW
  refine ⟨fun x => χW x, hχW, fun x => ?_⟩
  obtain ⟨t', ht'⟩ : ∃ t' : Over.mk (S.left.fromSpecResidueField x.1 ≫ S.hom) ⟶ TW,
      t'.left = Spec.map (S.left.residue x.1) ≫ W.fromSpecStalkOfMem x.1 x.2 :=
    ⟨Over.homMk (Spec.map (S.left.residue x.1) ≫ W.fromSpecStalkOfMem x.1 x.2) (by
      show (Spec.map (S.left.residue x.1) ≫ W.fromSpecStalkOfMem x.1 x.2) ≫ W.ι ≫ S.hom =
        S.left.fromSpecResidueField x.1 ≫ S.hom
      simp only [Scheme.fromSpecResidueField, Category.assoc,
        Scheme.Opens.fromSpecStalkOfMem_ι_assoc]), rfl⟩
  have hι : t'.left ≫ W.ι = S.left.fromSpecResidueField x.1 := by
    rw [ht', Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι]
    rfl
  have hcomp : t' ≫ ιW = (Over.homMk (S.left.fromSpecResidueField x.1) rfl :
      Over.mk (S.left.fromSpecResidueField x.1 ≫ S.hom) ⟶ S) := by
    apply Over.OverMorphism.ext
    exact hι
  have hpt : t'.left (IsLocalRing.closedPoint (S.left.residueField x.1)) = x := by
    apply W.ι.isOpenEmbedding.injective
    have h2 : (t'.left ≫ W.ι) (IsLocalRing.closedPoint (S.left.residueField x.1)) = x.1 := by
      rw [hι]
      exact Scheme.fromSpecResidueField_apply x.1 _
    exact h2
  have h1 := hval (S.left.residueField x.1) t'
  rw [hpt] at h1
  rw [← hcomp]
  exact (projectiveFibreEulerValue_comap n I ιW _ t' d _).mp h1

#print axioms projectiveFibreEulerValue_comap
#print axioms affineFieldPoints
#print axioms affineChart

end HodgeLean.Foundations.Library.Hilbert.ProjectiveFibreEulerChart
