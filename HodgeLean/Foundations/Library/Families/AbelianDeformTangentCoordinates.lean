module

public import HodgeLean.Foundations.Library.Families.AbelianDeformTangentCoordinatesProofs

/-! # Translated tensor coordinates on closed-fibre preimages

Compatible derivations on opens with affine closed-fibre preimage, and
derivations along an endomorphism on paired opens, carry natural translated
tensor coordinates. Under doubling these coordinates turn the source map into
twice refinement and the target map into pullback by doubling.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped MonoidalCategory CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized.AbelianDeformTangentCoordinates

open AbelianDeformGluing AbelianDeformMorphism AbelianDeformCohomology

universe u

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)
local notation "dbl[" X "]" => CategoryTheory.CartesianMonoidalCategory.lift (𝟙 X) (𝟙 X) ≫ μ[X]
local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom

/-- On every open of the deformation whose closed-fibre preimage is affine, the
compatible derivations with square-zero coefficients have natural tensor
coordinates: sections of the preimage tensored with the tangent coefficients at
the unit. On each affine open below, the coordinates are the translated chart
coordinates of the descended derivation.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). SGA 3, Exp. II, 4.11 (invariant
differentials of a group scheme, citation not checked against the text). -/
theorem exists_closedFibre_derivationsOn_tensorCoordinates
    {k S : Type u} [Field k] [CommRing S] [Algebra k S]
    (ρ : S →ₐ[k] k) (I : Ideal S) (hI : I * RingHom.ker ρ.toRingHom = ⊥)
    (X₀ : CommGrp (Over (Spec (CommRingCat.of k)))) {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of S)) (φ : X₀.X.left ⟶ X)
    (hφ : IsPullback φ X₀.X.hom p (σ[(ρ : S →+* k)]))
    {U : X₀.X.left.Opens} (hU : IsAffineOpen U)
    (ε : letI := sectionAlg X₀.X.hom U; Γ(X₀.X.left, U) →ₐ[k] k)
    (hunit : letI := sectionAlg X₀.X.hom U
      ∀ (A : Type u) [CommRing A] [Algebra k A],
        letI := AbelianDeformAffineCoordinatesProofs.commGroupOfPoints
          (AbelianDeformAffineCoordinatesProofs.affineOver k A) X₀
        AbelianDeformAffineCoordinatesProofs.affineOverMap ((Algebra.ofId k A).comp ε) ≫
          AbelianDeformAffineCoordinatesProofs.affineOpenOver X₀.X hU = 1)
    (coordinates : letI := sectionAlg X₀.X.hom U
      AugmentationDerivationCoordinates (I := I) ε) :
    letI := sectionAlg X₀.X.hom U
    ∃ e : DerivationCoordinateFamily (ρ : S →+* k) coordinates.coefficients X₀.X p I φ,
      IsDerivationTensorCoordinates ρ I X₀ p φ hU ε hunit coordinates e :=
  exists_closedFibre_derivationsOn_tensorCoordinates_aux ρ I hI X₀ p φ hφ hU ε hunit coordinates

/-- For an endomorphism over the base with a closed-fibre lift, derivations along
it on paired opens whose source lies over the target and has affine closed-fibre
preimage have natural tensor coordinates, given on affine pairs by the translated
target-chart coordinates of the descended derivation.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). SGA 3, Exp. II, 4.11 (invariant
differentials of a group scheme, citation not checked against the text). -/
theorem exists_closedFibre_derivationsAlongOn_tensorCoordinates
    {k S : Type u} [Field k] [CommRing S] [Algebra k S]
    (ρ : S →ₐ[k] k) (I : Ideal S) (hI : I * RingHom.ker ρ.toRingHom = ⊥)
    (X₀ : CommGrp (Over (Spec (CommRingCat.of k)))) {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of S)) (φ : X₀.X.left ⟶ X)
    (hφ : IsPullback φ X₀.X.hom p (σ[(ρ : S →+* k)]))
    (m : X ⟶ X) (hm : m ≫ p = p) (m₀ : X₀.X ⟶ X₀.X) (hm₀ : m₀.left ≫ φ = φ ≫ m)
    {U : X₀.X.left.Opens} (hU : IsAffineOpen U)
    (ε : letI := sectionAlg X₀.X.hom U; Γ(X₀.X.left, U) →ₐ[k] k)
    (hunit : letI := sectionAlg X₀.X.hom U
      ∀ (A : Type u) [CommRing A] [Algebra k A],
        letI := AbelianDeformAffineCoordinatesProofs.commGroupOfPoints
          (AbelianDeformAffineCoordinatesProofs.affineOver k A) X₀
        AbelianDeformAffineCoordinatesProofs.affineOverMap ((Algebra.ofId k A).comp ε) ≫
          AbelianDeformAffineCoordinatesProofs.affineOpenOver X₀.X hU = 1)
    (coordinates : letI := sectionAlg X₀.X.hom U
      AugmentationDerivationCoordinates (I := I) ε) :
    letI := sectionAlg X₀.X.hom U
    ∃ e : AlongCoordinateFamily (ρ : S →+* k) coordinates.coefficients X₀.X p I φ m,
      IsAlongTensorCoordinates ρ I X₀ p φ m m₀ hU ε hunit coordinates e :=
  exists_closedFibre_derivationsAlongOn_tensorCoordinates_aux ρ I hI X₀ p φ hφ m hm m₀ hm₀ hU ε
    hunit coordinates

/-- For coordinate families with the translated chart formulas, the induced Čech
isomorphisms carry the source comparison map to twice refinement and the target
comparison map to pullback by closed-fibre doubling.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). SGA 3, Exp. II, 4.11 (invariant
differentials of a group scheme, citation not checked against the text). -/
theorem closedFibreCech_doubling_faces
    {k S : Type u} [Field k] [CommRing S] [Algebra k S]
    (ρ : S →ₐ[k] k) (I : Ideal S) (hI : I * RingHom.ker ρ.toRingHom = ⊥)
    (X₀ : CommGrp (Over (Spec (CommRingCat.of k)))) {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of S)) (φ : X₀.X.left ⟶ X)
    (hφ : IsPullback φ X₀.X.hom p (σ[(ρ : S →+* k)]))
    [X₀.X.left.IsSeparated] (m : X ⟶ X) (hm : m ≫ p = p)
    (hdouble : (dbl[X₀.X]).left ≫ φ = φ ≫ m)
    {K : X.OrderedAffineCover} (F : MorphismCover m K K)
    (hAffine : ∀ U : X.Opens, IsAffineOpen U → IsAffineOpen (φ ⁻¹ᵁ U))
    (T : ComparisonMaps (p := p) (q := p) m hm I F)
    (refinement : CechPullback (𝟙 X₀.X)
      (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine K)
      (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine F.cover))
    (doubling : CechPullback (dbl[X₀.X])
      (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine K)
      (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine F.cover))
    (hrefinement : refinement.chart = F.source.index) (hdoubling : doubling.chart = F.target)
    {U : X₀.X.left.Opens} (hU : IsAffineOpen U)
    (ε : letI := sectionAlg X₀.X.hom U; Γ(X₀.X.left, U) →ₐ[k] k)
    (hunit : letI := sectionAlg X₀.X.hom U
      ∀ (A : Type u) [CommRing A] [Algebra k A],
        letI := AbelianDeformAffineCoordinatesProofs.commGroupOfPoints
          (AbelianDeformAffineCoordinatesProofs.affineOver k A) X₀
        AbelianDeformAffineCoordinatesProofs.affineOverMap ((Algebra.ofId k A).comp ε) ≫
          AbelianDeformAffineCoordinatesProofs.affineOpenOver X₀.X hU = 1)
    (coordinates : letI := sectionAlg X₀.X.hom U
      AugmentationDerivationCoordinates (I := I) ε)
    (e : letI := sectionAlg X₀.X.hom U
      DerivationCoordinateFamily (ρ : S →+* k) coordinates.coefficients X₀.X p I φ)
    (he : IsDerivationTensorCoordinates ρ I X₀ p φ hU ε hunit coordinates e)
    (e' : letI := sectionAlg X₀.X.hom U
      AlongCoordinateFamily (ρ : S →+* k) coordinates.coefficients X₀.X p I φ m)
    (he' : IsAlongTensorCoordinates ρ I X₀ p φ m (dbl[X₀.X]) hU ε hunit coordinates e') :
    letI := sectionAlg X₀.X.hom U
    let E := (coefficientFunctor (ρ : S →+* k) coordinates.coefficients).mapHomologicalComplex
      (ComplexShape.up ℕ)
    let eC := derivationCechIso (ρ : S →+* k) coordinates.coefficients X₀.X p I φ hAffine K e
      he.natural
    let eD := morphismCechIso (ρ : S →+* k) coordinates.coefficients X₀.X p I φ hAffine m F e'
      he'.natural
    T.source ≫ eD.hom = eC.hom ≫ ((2 : ℕ) • E.map refinement.cochain) ∧
      T.target ≫ eD.hom = eC.hom ≫ E.map doubling.cochain :=
  closedFibreCech_doubling_faces_aux ρ I hI X₀ p φ hφ m hm hdouble F hAffine T refinement doubling
    hrefinement hdoubling hU ε hunit coordinates e he e' he'

#print axioms exists_closedFibre_derivationsOn_tensorCoordinates
#print axioms exists_closedFibre_derivationsAlongOn_tensorCoordinates
#print axioms closedFibreCech_doubling_faces

end HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized.AbelianDeformTangentCoordinates
