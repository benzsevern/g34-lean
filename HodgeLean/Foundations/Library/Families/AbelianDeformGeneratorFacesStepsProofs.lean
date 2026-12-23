module

public import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorFacesStepsDefs
public import HodgeLean.Foundations.Library.Families.AbelianDeformTangentCoordinatesProofs
import all HodgeLean.Foundations.Library.Families.AbelianDeformTangentCoordinatesProofs

/-! Body for the generator faces of the closed-fibre Čech comparison: the general faces
`closedFibreCech_source_face` and `closedFibreCech_target_face` (`AbelianDeformTangentCoordinatesProofs`). -/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized.AbelianDeformGeneratorFacesSteps

open AbelianDeformGluing AbelianDeformMorphism AbelianDeformCohomology AbelianDeformTangentCoordinates

universe u

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)
local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom

theorem closedFibreCech_generator_faces_aux
    {k S : Type u} [Field k] [CommRing S] [Algebra k S]
    (ρ : S →ₐ[k] k) (I : Ideal S) (hI : I * RingHom.ker ρ.toRingHom = ⊥)
    (X₀ : CommGrp (Over (Spec (CommRingCat.of k)))) {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of S)) (φ : X₀.X.left ⟶ X)
    (hφ : IsPullback φ X₀.X.hom p (σ[(ρ : S →+* k)]))
    [X₀.X.left.IsSeparated] (m : X ⟶ X) (hm : m ≫ p = p)
    (m₀ : X₀.X ⟶ X₀.X) (hm₀ : m₀.left ≫ φ = φ ≫ m)
    {K : X.OrderedAffineCover} (F : MorphismCover m K K)
    (hAffine : ∀ U : X.Opens, IsAffineOpen U → IsAffineOpen (φ ⁻¹ᵁ U))
    (T : ComparisonMaps (p := p) (q := p) m hm I F)
    (refinement : CechPullback (𝟙 X₀.X)
      (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine K)
      (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine F.cover))
    (generator : CechPullback m₀
      (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine K)
      (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine F.cover))
    (hrefinement : refinement.chart = F.source.index) (hgenerator : generator.chart = F.target)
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
    (he' : IsAlongTensorCoordinates ρ I X₀ p φ m m₀ hU ε hunit coordinates e')
    (τ : letI := sectionAlg X₀.X.hom U
      coordinates.coefficients ⟶ coordinates.coefficients)
    (hτ : IsCoefficientDifferential X₀ m₀ hU ε hunit coordinates τ) :
    letI := sectionAlg X₀.X.hom U
    let E := (coefficientFunctor (ρ : S →+* k) coordinates.coefficients).mapHomologicalComplex
      (ComplexShape.up ℕ)
    let eC := derivationCechIso (ρ : S →+* k) coordinates.coefficients X₀.X p I φ hAffine K e
      he.natural
    let eD := morphismCechIso (ρ : S →+* k) coordinates.coefficients X₀.X p I φ hAffine m F e'
      he'.natural
    let eτ := (NatTrans.mapHomologicalComplex
      (Functor.whiskerRight ((MonoidalCategory.tensoringRight (ModuleCat.{u} k)).map τ)
        (ModuleCat.restrictScalars (ρ : S →+* k))) (ComplexShape.up ℕ)).app
      (structureCech X₀.X
        (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine F.cover))
    T.source ≫ eD.hom = eC.hom ≫ (E.map refinement.cochain ≫ eτ) ∧
      T.target ≫ eD.hom = eC.hom ≫ E.map generator.cochain := by
  intro E eC eD eτ
  exact ⟨closedFibreCech_source_face ρ I hI X₀ p φ hφ m hm m₀ hm₀ F hAffine T refinement
    hrefinement hU ε hunit coordinates e he e' he' τ hτ,
    closedFibreCech_target_face ρ I hI X₀ p φ hφ m hm m₀ hm₀ F hAffine T generator hgenerator hU ε
      hunit coordinates e he e' he'⟩

#print axioms closedFibreCech_generator_faces_aux

end HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized.AbelianDeformGeneratorFacesSteps
