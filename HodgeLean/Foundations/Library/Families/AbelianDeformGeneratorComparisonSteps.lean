module

public import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorComparisonStepsProofs

/-! # The generator cochain comparison on the closed fibre

For a deformation `p : X → Spec S` with closed fibre a commutative group object `X₀` over
`Spec k`, an endomorphism `m` of `X` over `S` with a closed-fibre lift `m₀`, unit-chart
tensor coordinates, and a coefficient form `τ` of the differential of `m₀`
(`IsCoefficientDifferential`), there are isomorphisms of the derivation and morphism Čech
complexes with the coefficient complexes of the closed fibre that carry the source
comparison map to refinement followed by `id ⊗ τ`, and the target comparison map to
pullback by `m₀`. This is the generator analogue of
`exists_closedFibre_doubling_cochain_comparison` (`AbelianDeformDoublingComparison`):
doubling is the case `m₀ = dbl`, `τ = 2 • 𝟙`.

What is claimed: the existence of the two Čech isomorphisms with the two face identities, as
an implication from `IsCoefficientDifferential X₀ m₀ … τ`. What is not claimed: that a
coefficient form `τ` exists for a given monoid endomorphism `m₀`, its identification with a
Lie-algebra map (`P.D` of `TwistClosedFibre`), the commutative group structure on the fibre
of a `TwistClosedFibre`, or the passage to homology. -/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized.AbelianDeformGeneratorComparisonSteps

open AbelianDeformGluing AbelianDeformMorphism AbelianDeformCohomology AbelianDeformTangentCoordinates
open AbelianDeformGeneratorFacesSteps (IsCoefficientDifferential)

universe u

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)
local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom

/-- For an endomorphism `m` of a deformation with a closed-fibre lift `m₀`, unit-chart tensor
coordinates and a coefficient form `τ` of the differential of `m₀`, the translated chart coordinates
assemble into isomorphisms of Čech complexes on the closed fibre under which the source comparison
map is refinement followed by `id ⊗ τ` and the target comparison map is pullback by `m₀`. Source:
G34 v1.5 §6, l.364–371 (thm:transfer and its proof: the deformation step behind it, SM.b; anchor
checked against source); SGA 3 (Demazure–Grothendieck, 1970 edition), Exp. II, §3 and 4.11 (the
differential of a group morphism on invariant derivations; citation not checked against the text);
template `exists_closedFibre_doubling_cochain_comparison` (`AbelianDeformDoublingComparison`). -/
theorem exists_closedFibre_generator_cochain_comparison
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
        T.target ≫ eD.hom = eC.hom ≫ E.map generator.cochain :=
  exists_closedFibre_generator_cochain_comparison_aux ρ I hI X₀ p φ hφ m hm m₀ hm₀ F hAffine T
    refinement generator hrefinement hgenerator hU ε hunit coordinates τ hτ

#print axioms exists_closedFibre_generator_cochain_comparison

end HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized.AbelianDeformGeneratorComparisonSteps
