module

public import HodgeLean.Foundations.Library.Families.AbelianDeformTangentCoordinatesDefs

/-! # The differential of a closed-fibre endomorphism in coefficient coordinates

For a commutative group object `X₀` over `Spec k`, an endomorphism `m₀` of `X₀`, a unit
chart and tensor coordinates `coordinates` for the derivations at the unit chart, a
`k`-linear endomorphism `τ` of the coefficient space is a coefficient form of the
differential of `m₀` when, on every pair of affine charts related by `m₀`, the
translated coordinates of a derivation and of its pushforward differ by `id ⊗ τ`.
This is the transformation law of `exists_translatedAffineChartCoordinates_monHom`
(`AbelianDeformAffineMonHomSteps`) in the case used by the Čech faces: base point the
source chart ring `C` (`A = C`), coefficients `C ⊗[k] I`, `f = algebraMap E C`, with the
additive map `dh` given by `id ⊗ τ` in coordinates. For doubling, `τ = 2 • 𝟙`. -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized.AbelianDeformGeneratorFacesSteps

open AbelianDeformAffineCoordinatesProofs (commGroupOfPoints affineOver affineOverMap
  affineOpenOver translatedAffineChartCoordinates)

universe u

local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom

/-- `τ` is a coefficient form of the differential of the endomorphism `m₀` at the unit chart: for
affine charts `src : Spec C → X₀` and `tgt : Spec E → X₀` with
`src ≫ m₀ = Spec (algebraMap E C) ≫ tgt`, a derivation `v` on `C` and `w = v ∘ algebraMap E C` on
`E`, both with values in `C ⊗[k] I`, if `t` gives the translated coordinates of `v` then
`(id ⊗ τ) t` gives the translated coordinates of `w`. Source: G34 v1.5 §6, l.364–371 (thm:transfer
and its proof: the deformation step behind it, SM.b; anchor checked against source); SGA 3
(Demazure–Grothendieck, 1970 edition), Exp. II, §3 and 4.11 (the differential of a group morphism on
invariant derivations; citation not checked against the text); template
`translatedAffineChartCoordinates_doubling` (`AbelianDeformAffineCoordinatesProofs`). -/
structure IsCoefficientDifferential {k I : Type u} [Field k] [AddCommGroup I] [Module k I]
    (X₀ : CommGrp (Over (Spec (CommRingCat.of k)))) (m₀ : X₀.X ⟶ X₀.X)
    {U : X₀.X.left.Opens} (hU : IsAffineOpen U)
    (ε : letI := sectionAlg X₀.X.hom U; Γ(X₀.X.left, U) →ₐ[k] k)
    (hunit : letI := sectionAlg X₀.X.hom U
      ∀ (A : Type u) [CommRing A] [Algebra k A],
        letI := commGroupOfPoints (affineOver k A) X₀
        affineOverMap ((Algebra.ofId k A).comp ε) ≫ affineOpenOver X₀.X hU = 1)
    (coordinates : letI := sectionAlg X₀.X.hom U
      AugmentationDerivationCoordinates (I := I) ε)
    (τ : letI := sectionAlg X₀.X.hom U
      coordinates.coefficients ⟶ coordinates.coefficients) : Prop where
  chart : letI := sectionAlg X₀.X.hom U
    ∀ {C E : Type u} [CommRing C] [CommRing E] [Algebra k C] [Algebra k E] [Algebra E C]
      [IsScalarTower k E C] (src : affineOver k C ⟶ X₀.X) (tgt : affineOver k E ⟶ X₀.X)
      (v : Derivation k C (C ⊗[k] I)) (w : Derivation k E (C ⊗[k] I)),
      src ≫ m₀ = affineOverMap (IsScalarTower.toAlgHom k E C) ≫ tgt →
      (∀ x, v (algebraMap E C x) = w x) →
      ∀ t : C ⊗[k] coordinates.coefficients,
        coordinates.equiv C t =
          translatedAffineChartCoordinates X₀ (affineOpenOver X₀.X hU) ε (hunit C) src v →
        translatedAffineChartCoordinates X₀ (affineOpenOver X₀.X hU) ε (hunit C) tgt w =
          coordinates.equiv C (LinearMap.lTensor C τ.hom t)

end HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized.AbelianDeformGeneratorFacesSteps
