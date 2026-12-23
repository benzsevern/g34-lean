module

public import HodgeLean.Foundations.Library.Families.AbelianDeformDoublingComparisonProofs

/-! # Closed-fibre comparison for doubling

Affine augmentation coordinates induce the comparison of the two Čech maps.
For degree two, the structure-sheaf formulas and injective refinement give
the common factor for the derivation maps.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized

open AbelianDeformGluing AbelianDeformMorphism AbelianDeformCohomology

universe u

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)
local notation "dbl[" X "]" => CategoryTheory.CartesianMonoidalCategory.lift (𝟙 X) (𝟙 X) ≫ μ[X]
local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom

/-- At a rational point of a finite type affine chart, derivations with augmented
coefficients are obtained by extending the fixed tangent coefficients. The
normalization on elementary tensors determines the coordinate maps.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). Mathlib v4.36.0,
`KaehlerDifferential.linearMapEquivDerivation` and `dualTensorHomEquiv`. -/
theorem exists_augmentation_derivation_tensorCoordinates
    {k B I : Type u} [Field k] [CommRing B] [Algebra k B] [Algebra.FiniteType k B]
    [AddCommGroup I] [Module k I] (ε : B →ₐ[k] k) :
    Nonempty (AugmentationDerivationCoordinates (I := I) ε) :=
  exists_augmentation_derivation_tensorCoordinates_aux ε

/-- Assemble the translated chart coordinates into isomorphisms of Čech
complexes on the closed fibre. The source comparison is twice refinement,
and the target comparison is pullback by closed-fibre doubling.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
theorem exists_closedFibre_doubling_cochain_comparison
    {k S : Type u} [Field k] [CommRing S] [Algebra k S]
    (ρ : S →ₐ[k] k) (I : Ideal S) (hI : I * RingHom.ker ρ.toRingHom = ⊥)
    (X₀ : CommGrp (Over (Spec (CommRingCat.of k)))) [X₀.X.left.IsSeparated] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of S)) (φ : X₀.X.left ⟶ X)
    (hφ : IsPullback φ X₀.X.hom p (σ[(ρ : S →+* k)]))
    (m : X ⟶ X) (hm : m ≫ p = p) (hdouble : (dbl[X₀.X]).left ≫ φ = φ ≫ m)
    {K : X.OrderedAffineCover} (F : MorphismCover m K K)
    (hAffine : ∀ U : X.Opens, IsAffineOpen U → IsAffineOpen (φ ⁻¹ᵁ U))
    (T : ComparisonMaps (p := p) (q := p) m hm I F)
    (refinement : CechPullback (𝟙 X₀.X) (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine K)
      (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine F.cover))
    (doubling : CechPullback (dbl[X₀.X]) (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine K)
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
      AugmentationDerivationCoordinates (I := I) ε) :
    letI := sectionAlg X₀.X.hom U
    let E := ((MonoidalCategory.tensorRight coordinates.coefficients) ⋙
      ModuleCat.restrictScalars (ρ : S →+* k)).mapHomologicalComplex (ComplexShape.up ℕ)
    ∃ (eC : derivationCech p I K ≅ E.obj (structureCech X₀.X (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine K)))
      (eD : morphismCech (p := p) (q := p) m I F ≅
        E.obj (structureCech X₀.X (AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine F.cover))),
      T.source ≫ eD.hom = eC.hom ≫ ((2 : ℕ) • E.map refinement.cochain) ∧
      T.target ≫ eD.hom = eC.hom ≫ E.map doubling.cochain :=
  exists_closedFibre_doubling_cochain_comparison_aux ρ I hI X₀ p φ hφ m hm hdouble F hAffine T refinement doubling hrefinement hdoubling hU ε hunit
    coordinates

/-- Pass the cochain comparison through the tensor functor and restrict scalars.
Injective refinement in degree two gives the common injective factor.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). Mathlib v4.36.0,
`ShortComplex.mapHomologyIso_hom_naturality`. -/
theorem doubling_homology_of_cochain_comparison
    {k S : Type u} [Field k] [CommRing S] (ρ : S →+* k) (V : ModuleCat.{u} k)
    {C₀ D₀ : CochainComplex (ModuleCat.{u} k) ℕ} (refinement doubling : C₀ ⟶ D₀)
    (hinjective : Function.Injective (HomologicalComplex.homologyMap refinement 2).hom)
    (hfour : ∀ x : C₀.homology 2, (HomologicalComplex.homologyMap doubling 2).hom x =
      (4 : k) • (HomologicalComplex.homologyMap refinement 2).hom x)
    {C D : CochainComplex (ModuleCat.{u} S) ℕ} (source target : C ⟶ D) :
    let E := ((MonoidalCategory.tensorRight V) ⋙ ModuleCat.restrictScalars ρ).mapHomologicalComplex
      (ComplexShape.up ℕ)
    ∀ (eC : C ≅ E.obj C₀) (eD : D ≅ E.obj D₀),
      source ≫ eD.hom = eC.hom ≫ ((2 : ℕ) • E.map refinement) →
      target ≫ eD.hom = eC.hom ≫ E.map doubling →
      ∃ r : C.homology 2 →ₗ[S] D.homology 2, Function.Injective r ∧
        ∀ x, (HomologicalComplex.homologyMap source 2).hom x = (2 : S) • r x ∧
          (HomologicalComplex.homologyMap target 2).hom x = (4 : S) • r x :=
  doubling_homology_of_cochain_comparison_aux ρ V refinement doubling hinjective hfour source target

#print axioms exists_augmentation_derivation_tensorCoordinates
#print axioms exists_closedFibre_doubling_cochain_comparison
#print axioms doubling_homology_of_cochain_comparison

end HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized
