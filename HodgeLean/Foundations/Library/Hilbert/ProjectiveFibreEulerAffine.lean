module

public import HodgeLean.Foundations.Library.Hilbert.ProjectiveFibreEulerAffineProofs

/-! # Fibre Euler values over an affine base

Two statements under the affine-chart statement `projectiveFibreEuler_affineChart`. For a
projective morphism to the spectrum of a Noetherian ring and a coherent module with flat sections
on affine opens, one locally constant function on the spectrum gives the Euler value of the fibre
over every field-valued point, at the prime under the point. Over an affine base, the fibre of an
embedded family at a field point has the Euler values of the fibre of the family over the spectrum
of the ring of global sections along the point. Higher cohomology ranks of individual fibres and
non-flat families are outside these statements.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules (sectionModuleOverBase)
open HodgeLean.Foundations.Curves.Picard.Families (Product productMap)
open HodgeLean.Foundations.Library.BaseChange.FibreEulerConstancy (HasOrderedCechEulerValue)

namespace HodgeLean.Foundations.Library.Hilbert

universe u

/-- One locally constant function on the spectrum of a Noetherian ring gives the Euler value of
the fibre of a projective flat coherent family over every field-valued point, at the prime under
the point, on every ordered affine cover of the fibre.
Source: Stacks Project (2026), Lemma 36.30.1 (Tag 0A1H, perfect complex computing cohomology after
every base change) and Lemma 30.2.6 (Tag 01XD, affine Čech comparison). -/
theorem projectiveFibreEuler_fieldPointsOnSpec {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [IsProjective f] (M : X.Modules)
    [M.IsQuasicoherent] [M.IsFiniteType]
    (hflat : ∀ U : X.Opens, IsAffineOpen U → Module.Flat R (sectionModuleOverBase f M U)) :
    ∃ χ : PrimeSpectrum R → ℤ, IsLocallyConstant χ ∧
      ∀ (A : Type u) [Field A] [Algebra R A],
        ∀ K : (Limits.pullback f (Scheme.TwoAffineOpenCover.specMap R A)).OrderedAffineCover,
          HasOrderedCechEulerValue (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R A))
            ((Scheme.Modules.pullback
              (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R A))).obj M) K
            (χ (PrimeSpectrum.comap (algebraMap R A) (IsLocalRing.closedPoint A))) :=
  ProjectiveFibreEulerAffineProofs.projectiveFibreEuler_fieldPointsOnSpec_aux f M hflat

example {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
    [IsProjective f] (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    (hflat : ∀ U : X.Opens, IsAffineOpen U → Module.Flat R (sectionModuleOverBase f M U)) :
    ∃ χ : PrimeSpectrum R → ℤ, IsLocallyConstant χ := by
  obtain ⟨χ, hχ, -⟩ := projectiveFibreEuler_fieldPointsOnSpec f M hflat
  exact ⟨χ, hχ⟩

/-- Over an affine base, the Euler values of the degree twist on the fibre of the family over the
spectrum of the ring of global sections, along a field point, are the Euler values of the twist on
the fibre of the embedded family at that point. Source: Hartshorne, Algebraic Geometry (1977),
Chapter II, Theorem 3.3 (fibred products, pasting), citation not checked against the text; Stacks
Project (2026), Lemma 30.2.6 (Tag 01XD, affine Čech comparison). -/
theorem projectiveFibreEuler_affineFibreTransport (n d : ℕ) (T : Over (Spec ↧ℂ))
    [IsAffine T.left] (J : (Product (degreeProjectiveSpace n) T).IdealSheafData)
    (K : Type) [Field K] {s : Spec (CommRingCat.of K) ⟶ Spec ↧ℂ} (t : Over.mk s ⟶ T) (χ : ℤ)
    (h : ∀ K' : (Limits.pullback
        (J.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom T.hom ≫ T.left.isoSpec.hom)
        (t.left ≫ T.left.isoSpec.hom)).OrderedAffineCover,
      HasOrderedCechEulerValue
        (Limits.pullback.snd
          (J.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom T.hom ≫ T.left.isoSpec.hom)
          (t.left ≫ T.left.isoSpec.hom))
        ((Scheme.Modules.pullback (Limits.pullback.fst
          (J.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom T.hom ≫ T.left.isoSpec.hom)
          (t.left ≫ T.left.isoSpec.hom))).obj
          ((Scheme.Modules.pullback (J.subschemeι ≫ pullback.fst (degreeProjectiveSpace n).hom T.hom)).obj
            (projectiveDegreeTwist n d))) K' χ) :
    projectiveFibreEulerValue n J K t d χ :=
  ProjectiveFibreEulerAffineProofs.projectiveFibreEuler_affineFibreTransport_aux n d T J K t χ h

example (n d : ℕ) (T : Over (Spec ↧ℂ)) [IsAffine T.left]
    (J : (Product (degreeProjectiveSpace n) T).IdealSheafData)
    (K : Type) [Field K] {s : Spec (CommRingCat.of K) ⟶ Spec ↧ℂ} (t : Over.mk s ⟶ T) (χ : ℤ)
    (h : ∀ K' : (Limits.pullback
        (J.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom T.hom ≫ T.left.isoSpec.hom)
        (t.left ≫ T.left.isoSpec.hom)).OrderedAffineCover,
      HasOrderedCechEulerValue
        (Limits.pullback.snd
          (J.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom T.hom ≫ T.left.isoSpec.hom)
          (t.left ≫ T.left.isoSpec.hom))
        ((Scheme.Modules.pullback (Limits.pullback.fst
          (J.subschemeι ≫ pullback.snd (degreeProjectiveSpace n).hom T.hom ≫ T.left.isoSpec.hom)
          (t.left ≫ T.left.isoSpec.hom))).obj
          ((Scheme.Modules.pullback (J.subschemeι ≫ pullback.fst (degreeProjectiveSpace n).hom T.hom)).obj
            (projectiveDegreeTwist n d))) K' χ) :
    ∃ c : ℤ, projectiveFibreEulerValue n J K t d c :=
  ⟨χ, projectiveFibreEuler_affineFibreTransport n d T J K t χ h⟩

#print axioms projectiveFibreEuler_fieldPointsOnSpec
#print axioms projectiveFibreEuler_affineFibreTransport

end HodgeLean.Foundations.Library.Hilbert
