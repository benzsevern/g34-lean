module

public import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorPackagingStepsProofs

/-! # The unit-16 packaging of the generator comparison

Piece 16d of SM.b unit 16 (`generator_twist_comparison_coordinates_aux`,
`AbelianDeformTwistHandoffProofs`). Four statements:

* a monoid endomorphism `m₀` of a commutative group object over `Spec k` has a coefficient
  form `τ` of its differential (`IsCoefficientDifferential`) for any unit chart and tensor
  coordinates; this is the input of `exists_closedFibre_generator_cochain_comparison` that
  nothing produced before;
* for a closed fibre given by a relative group law with an endomorphism `g` and a linear map
  `D` on the Lie algebra satisfying the tangent-point law of `TwistClosedFibre.D_on_points`,
  the coordinate coefficients are `Lie ⊗ I` in such a way that every coefficient form of the
  differential of `g` is `D ⊗ id`;
* the `k`-module structure of an ideal of a `k`-algebra obtained from `algebraMap` by
  `Module.compHom` is the submodule structure (the two meet in unit 16: `GeneratorTwistCoordinates`
  uses the first, `AugmentationDerivationCoordinates (I := ker π)` the second);
* the packaging: from a coefficient form `τ` of the differential of the generator of a
  `TwistClosedFibre` and an identification of the coefficients with `Lie ⊗ ker π` carrying
  `τ` to `D ⊗ id`, the coordinates `GeneratorTwistCoordinates` exist.

What is claimed: these four statements, each as an implication from its binders. What is not
claimed: the commutativity of the group law of a `TwistClosedFibre` (an input here, from
`isCommMonObj_of_isProper_of_geometricallyIntegral` at the consumer), the existence of a unit
chart or of tensor coordinates, and unit 17. -/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized.AbelianDeformGeneratorPackagingSteps

open AbelianDeformAffineCoordinatesProofs (commGroupOfPoints affineOver affineOverMap affineOpenOver)
open AbelianDeformGeneratorFacesSteps (IsCoefficientDifferential)
open AbelianDeformMorphism (ComparisonMaps MorphismCover)
open AbelianDeformPolarisation (Lie tangentPoint)
open AbelianDeformTwistHandoff (TwistClosedFibre GeneratorTwistCoordinates)
open GoodReductionJacobian (RelativeGroupLaw)

universe u

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)
local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom
local macro "fibreGroup[" G:term ", " L:term ", " h:term "]" : term =>
  `(@CommGrp.mk _ _ _ _ (Over.mk ($G).hom) ($L).grpObjOverMk $h)

/-- A monoid endomorphism `m₀` of a commutative group object over `Spec k` has a coefficient form of
its differential: for a unit chart and tensor coordinates of the derivations at the unit, some
`k`-linear `τ` on the coefficient space satisfies `IsCoefficientDifferential`. Source: SGA 3
(Demazure–Grothendieck, 1970 edition), Exp. II, §3 and 4.11 (the Lie functor is functorial in group
morphisms; invariant derivations; citation not checked against the text); G34 v1.5 §6, l.364–371
(thm:transfer and its proof: the deformation step behind it, SM.b; anchor checked against source);
chart-level form `exists_translatedAffineChartCoordinates_monHom`
(`AbelianDeformAffineMonHomSteps`). -/
theorem exists_isCoefficientDifferential_of_isMonHom
    {k I : Type u} [Field k] [AddCommGroup I] [Module k I]
    (X₀ : CommGrp (Over (Spec (CommRingCat.of k)))) (m₀ : X₀.X ⟶ X₀.X) [hm₀ : IsMonHom m₀]
    {U : X₀.X.left.Opens} (hU : IsAffineOpen U)
    (ε : letI := sectionAlg X₀.X.hom U; Γ(X₀.X.left, U) →ₐ[k] k)
    (hunit : letI := sectionAlg X₀.X.hom U
      ∀ (A : Type u) [CommRing A] [Algebra k A],
        letI := commGroupOfPoints (affineOver k A) X₀
        affineOverMap ((Algebra.ofId k A).comp ε) ≫ affineOpenOver X₀.X hU = 1)
    (coordinates : letI := sectionAlg X₀.X.hom U
      AugmentationDerivationCoordinates (I := I) ε) :
    letI := sectionAlg X₀.X.hom U
    ∃ τ : coordinates.coefficients ⟶ coordinates.coefficients,
      IsCoefficientDifferential X₀ m₀ hU ε hunit coordinates τ :=
  exists_isCoefficientDifferential_of_isMonHom_aux X₀ m₀ hU ε hunit coordinates

/-- For the closed fibre of a relative group law `L` on `G` over `Spec k` (commutative by `hcomm`), an
endomorphism `g` and a linear map `D` on `Lie G L` with the tangent-point law
`tangentPoint (D v) = tangentPoint v ≫ g`, the coordinate coefficients are isomorphic to
`Lie G L ⊗[k] I` by some `c` under which every coefficient form `τ` of the differential of `g` is
`D ⊗ id`. Source: G34 v1.5 §2.1 (closed-fibre tangent, checked against source); SGA 3
(Demazure–Grothendieck, 1970 edition), Exp. II, §3 and 4.11 (Lie algebra as derivations at the unit,
citation not checked against the text); FLT port at 6e837e75,
`Scheme.exists_tangentPoints_equiv_linearMap_cotangentSpace` (natural tangent-point coordinates). -/
theorem exists_coefficients_iso_lie_rTensor
    {k I : Type u} [Field k] [AddCommGroup I] [Module k I]
    (G : Over (Spec (CommRingCat.of k))) (L : RelativeGroupLaw k G.hom)
    (hcomm : letI := L.grpObjOverMk; IsCommMonObj (Over.mk G.hom))
    (g : G ⟶ G) (D : Lie G L →ₗ[k] Lie G L)
    (hD : ∀ v, (tangentPoint G L (D v)).val = (tangentPoint G L v).val ≫ g.left)
    {U : (fibreGroup[G, L, hcomm]).X.left.Opens} (hU : IsAffineOpen U)
    (ε : letI := sectionAlg (fibreGroup[G, L, hcomm]).X.hom U
      Γ((fibreGroup[G, L, hcomm]).X.left, U) →ₐ[k] k)
    (hunit : letI := sectionAlg (fibreGroup[G, L, hcomm]).X.hom U
      ∀ (A : Type u) [CommRing A] [Algebra k A],
        letI := commGroupOfPoints (affineOver k A) (fibreGroup[G, L, hcomm])
        affineOverMap ((Algebra.ofId k A).comp ε) ≫
          affineOpenOver (fibreGroup[G, L, hcomm]).X hU = 1)
    (coordinates : letI := sectionAlg (fibreGroup[G, L, hcomm]).X.hom U
      AugmentationDerivationCoordinates (I := I) ε) :
    letI := sectionAlg (fibreGroup[G, L, hcomm]).X.hom U
    ∃ c : coordinates.coefficients ≅ ModuleCat.of k (Lie G L ⊗[k] I),
      ∀ τ : coordinates.coefficients ⟶ coordinates.coefficients,
        IsCoefficientDifferential (fibreGroup[G, L, hcomm]) (Over.homMk g.left (Over.w g))
          hU ε hunit coordinates τ →
        τ ≫ c.hom = c.hom ≫ ModuleCat.ofHom (LinearMap.rTensor I D) :=
  exists_coefficients_iso_lie_rTensor_aux G L hcomm g D hD hU ε hunit coordinates

/-- On an ideal `J` of a `k`-algebra `R'`, the `k`-module structure pulled back from the
`R'`-module structure along `algebraMap k R'` is the submodule structure.
Source: Mathlib v4.36.0, `Algebra.smul_def` (Mathlib/Algebra/Algebra/Defs.lean) and
`Module.ext'` (Mathlib/Algebra/Module/Defs.lean). -/
theorem ideal_module_compHom_algebraMap_eq
    {k R' : Type u} [CommSemiring k] [CommRing R'] [Algebra k R'] (J : Ideal R') :
    (Module.compHom J (algebraMap k R') : Module k J) = (inferInstance : Module k J) :=
  ideal_module_compHom_algebraMap_eq_aux J

/-- The unit-16 packaging: for a `TwistClosedFibre` `P` of a separated `f` whose group law is
commutative, a unit chart, tensor coordinates with coefficients in `ker π`, a coefficient form
`τ` of the differential of the generator and an identification `c` of the coefficients with
`Lie ⊗ ker π` carrying `τ` to `P.D ⊗ id`, the generator twist coordinates exist.
Source: G34 v1.5 §6, l.364–371 (thm:transfer and its proof: the deformation step behind it,
SM.b; anchor checked against source); G34 v1.5 §2.1 (moduli setting, checked against source);
template `doubling_homology_of_cochain_comparison` (`AbelianDeformDoublingComparison`);
The Stacks Project (2026), §20.15, Lemma 20.15.1, Tag 01FD (Čech refinement, as in
`IsPullbackOperator`). -/
theorem nonempty_generatorTwistCoordinates_of_isCoefficientDifferential
    {k R' R : Type u} [Field k] [CommRing R'] [CommRing R] [Algebra k R'] [Algebra k R]
    (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k) (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) [IsSeparated f]
    (j : X ⟶ X) (hj : j ≫ f = f)
    {K : X.OrderedAffineCover} (F : MorphismCover j K K)
    (T : ComparisonMaps j
      ((Category.assoc j f σ[(π : R' →+* R)]).symm.trans
        (congrArg (· ≫ σ[(π : R' →+* R)]) hj)) (RingHom.ker (π : R' →+* R)) F)
    (P : TwistClosedFibre (ρ : R →+* k) f j K)
    (hcomm : letI := P.group.grpObjOverMk; IsCommMonObj (Over.mk P.fibre.hom))
    {U : (fibreGroup[P.fibre, P.group, hcomm]).X.left.Opens} (hU : IsAffineOpen U)
    (ε : letI := sectionAlg (fibreGroup[P.fibre, P.group, hcomm]).X.hom U
      Γ((fibreGroup[P.fibre, P.group, hcomm]).X.left, U) →ₐ[k] k)
    (hunit : letI := sectionAlg (fibreGroup[P.fibre, P.group, hcomm]).X.hom U
      ∀ (A : Type u) [CommRing A] [Algebra k A],
        letI := commGroupOfPoints (affineOver k A) (fibreGroup[P.fibre, P.group, hcomm])
        affineOverMap ((Algebra.ofId k A).comp ε) ≫
          affineOpenOver (fibreGroup[P.fibre, P.group, hcomm]).X hU = 1)
    (coordinates : letI := sectionAlg (fibreGroup[P.fibre, P.group, hcomm]).X.hom U
      AugmentationDerivationCoordinates (I := RingHom.ker (π : R' →+* R)) ε)
    (τ : letI := sectionAlg (fibreGroup[P.fibre, P.group, hcomm]).X.hom U
      coordinates.coefficients ⟶ coordinates.coefficients)
    (hτ : IsCoefficientDifferential (fibreGroup[P.fibre, P.group, hcomm])
      (Over.homMk P.generator.left (Over.w P.generator)) hU ε hunit coordinates τ)
    (c : letI := sectionAlg (fibreGroup[P.fibre, P.group, hcomm]).X.hom U
      coordinates.coefficients ≅
        ModuleCat.of k (Lie P.fibre P.group ⊗[k] RingHom.ker (π : R' →+* R)))
    (hc : letI := sectionAlg (fibreGroup[P.fibre, P.group, hcomm]).X.hom U
      τ ≫ c.hom = c.hom ≫
        ModuleCat.ofHom (LinearMap.rTensor (RingHom.ker (π : R' →+* R)) P.D)) :
    Nonempty (GeneratorTwistCoordinates (π : R' →+* R) (ρ : R →+* k) f j hj T P) :=
  nonempty_generatorTwistCoordinates_of_isCoefficientDifferential_aux π ρ hπ hsmall f j hj F T P
    hcomm hU ε hunit coordinates τ hτ c hc

#print axioms exists_isCoefficientDifferential_of_isMonHom
#print axioms exists_coefficients_iso_lie_rTensor
#print axioms ideal_module_compHom_algebraMap_eq
#print axioms nonempty_generatorTwistCoordinates_of_isCoefficientDifferential

end HodgeLean.Foundations.Library.Families.AbelianDeformUnpolarized.AbelianDeformGeneratorPackagingSteps
