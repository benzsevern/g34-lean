module

public import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorFacesStepsProofs

/-! # Generator faces of the closed-fibre Čech comparison

For a deformation `p : X → Spec S` with closed fibre a commutative group object `X₀` over
`Spec k`, an endomorphism `m` of `X` over `S` with a closed-fibre lift `m₀`, and natural
coordinate families with the translated chart formulas, the induced Čech isomorphisms
carry the source comparison map to refinement followed by the coefficient map `id ⊗ τ`,
and the target comparison map to pullback by `m₀`, whenever `τ` is a coefficient form of
the differential of `m₀` (`IsCoefficientDifferential`). This generalizes
`closedFibreCech_doubling_faces` (`AbelianDeformTangentCoordinates`) from doubling with
`2 •` to an endomorphism `m₀`; doubling is the case `m₀ = dbl`, `τ = 2 • 𝟙`.

What is claimed: the two face identities below, as an implication from the coordinate
conditions and from `IsCoefficientDifferential`. What is not claimed: that a coefficient
form `τ` exists for a monoid endomorphism `m₀` (the chart-level differential
`exists_translatedAffineChartCoordinates_monHom` gives an additive map `dh` for each
coefficient module, not one `τ`), its identification with a Lie-algebra map, the Čech
comparison isomorphisms themselves, or their homology. -/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized.AbelianDeformGeneratorFacesSteps

open AbelianDeformGluing AbelianDeformMorphism AbelianDeformCohomology AbelianDeformTangentCoordinates

universe u

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)
local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom

/-- For coordinate families with the translated chart formulas along a closed-fibre lift `m₀` of
`m`, and a coefficient form `τ` of the differential of `m₀`, the induced Čech isomorphisms carry the
source comparison map to refinement followed by `id ⊗ τ` on the coefficients, and the target
comparison map to pullback by `m₀`. Source: G34 v1.5 §6, l.364–371 (thm:transfer and its proof: the
deformation step behind it, SM.b; anchor checked against source); SGA 3 (Demazure–Grothendieck, 1970
edition), Exp. II, §3 and 4.11 (the differential of a group morphism on invariant derivations;
citation not checked against the text); templates `closedFibreCech_doubling_faces`
(`AbelianDeformTangentCoordinates`) and the private `source_pair_coordinates`,
`target_pair_coordinates`, `source_face`, `target_face` (`AbelianDeformTangentCoordinatesProofs`).
-/
theorem closedFibreCech_generator_faces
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
      T.target ≫ eD.hom = eC.hom ≫ E.map generator.cochain :=
  closedFibreCech_generator_faces_aux ρ I hI X₀ p φ hφ m hm m₀ hm₀ F hAffine T refinement generator
    hrefinement hgenerator hU ε hunit coordinates e he e' he' τ hτ

#print axioms closedFibreCech_generator_faces

end HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized.AbelianDeformGeneratorFacesSteps
