module

public import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorFacesSteps
public import HodgeLean.Foundations.Library.Families.AbelianDeformTangentCoordinates

/-! Proofs for the generator cochain comparison on the closed fibre. -/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized.AbelianDeformGeneratorComparisonSteps

open AbelianDeformGluing AbelianDeformMorphism AbelianDeformCohomology AbelianDeformTangentCoordinates
open AbelianDeformGeneratorFacesSteps (IsCoefficientDifferential)

universe u

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)
local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom

theorem exists_closedFibre_generator_cochain_comparison_aux
    {k S : Type u} [Field k] [CommRing S] [Algebra k S]
    (ρ : S →ₐ[k] k) (I : Ideal S) (hI : I * RingHom.ker ρ.toRingHom = ⊥)
    (X₀ : CommGrp (Over (Spec (CommRingCat.of k)))) [X₀.X.left.IsSeparated] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of S)) (φ : X₀.X.left ⟶ X)
    (hφ : IsPullback φ X₀.X.hom p (σ[(ρ : S →+* k)]))
    (m : X ⟶ X) (hm : m ≫ p = p) (m₀ : X₀.X ⟶ X₀.X) (hm₀ : m₀.left ≫ φ = φ ≫ m)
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
    (τ : letI := sectionAlg X₀.X.hom U
      coordinates.coefficients ⟶ coordinates.coefficients)
    (hτ : IsCoefficientDifferential X₀ m₀ hU ε hunit coordinates τ) :
    letI := sectionAlg X₀.X.hom U
    let E := (coefficientFunctor (ρ : S →+* k) coordinates.coefficients).mapHomologicalComplex
      (ComplexShape.up ℕ)
    let eτ := (NatTrans.mapHomologicalComplex
      (Functor.whiskerRight ((MonoidalCategory.tensoringRight (ModuleCat.{u} k)).map τ)
        (ModuleCat.restrictScalars (ρ : S →+* k))) (ComplexShape.up ℕ)).app
      (structureCech X₀.X
        (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine F.cover))
    ∃ (eC : derivationCech p I K ≅ E.obj (structureCech X₀.X
        (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine K)))
      (eD : morphismCech (p := p) (q := p) m I F ≅ E.obj (structureCech X₀.X
        (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine F.cover))),
      T.source ≫ eD.hom = eC.hom ≫ (E.map refinement.cochain ≫ eτ) ∧
        T.target ≫ eD.hom = eC.hom ≫ E.map generator.cochain := by
  obtain ⟨e, he⟩ :=
    AbelianDeformTangentCoordinates.exists_closedFibre_derivationsOn_tensorCoordinates ρ I hI X₀ p
      φ hφ hU ε hunit coordinates
  obtain ⟨e', he'⟩ :=
    AbelianDeformTangentCoordinates.exists_closedFibre_derivationsAlongOn_tensorCoordinates ρ I hI
      X₀ p φ hφ m hm m₀ hm₀ hU ε hunit coordinates
  exact ⟨_, _, AbelianDeformGeneratorFacesSteps.closedFibreCech_generator_faces ρ I hI X₀ p φ hφ m
    hm m₀ hm₀ F hAffine T refinement generator hrefinement hgenerator hU ε hunit coordinates e he
    e' he' τ hτ⟩

end HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized.AbelianDeformGeneratorComparisonSteps
