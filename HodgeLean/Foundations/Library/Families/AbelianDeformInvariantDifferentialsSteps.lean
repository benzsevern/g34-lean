module

public import HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsTranslateProofs
public import HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsUniqueProofs
public import HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsExistsProofs
public import HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsCoordinatesProofs
public import HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentialsGlueProofs

/-!
# Units of the remaining gap of the invariant-differential wrappers

One-step statements whose assembly gives the wrappers `kaehlerDifferential_affine_equiv_invariant`
(b) and `translation_trivializes_derivationPresheaf_exp` (a) of
`AbelianDeformInvariantDifferentials.lean`; the assemblies are in
`AbelianDeformInvariantDifferentialsProofs.lean`. Each statement names its consumer.

Units: U1 `translationDerivation_ext`, `mulRight_thickPoint_eq_derivationPoint`;
U2 `eq_zero_of_mulRight_thickPoint_eq`, `translationDerivation_factor_eq_zero`;
U3 `exists_mulRight_thickPoint_eq_derivationPoint`,
`exists_translationDerivation_factor_D`; U4
`finiteDimensional_cotangentSpace_of_section`,
`exists_derivation_tensor_dual_equiv`,
`restrictIdealCoefficient_translationFormula`; U5
`derivation_ext_of_le_affine`, `exists_derivationPresheaf_iso_of_affine`.

The thick point `(x₀, s)` enters as a morphism `g` into
`X ×_k Spec (k ⊕ N)` with prescribed projections; such a `g` exists by the
universal property of the pullback (`thickBase_fac` in
`AbelianDeformInvariantDifferentialsSupportThickPoints.lean`).

Not claimed: anything about cohomology, or the Atiyah-class form of the line
obstruction. Implication from a group law on a scheme over a field to
coordinates on derivations.
-/


@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GoodReductionJacobian
open scoped TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentials

open AbelianDeformPolarisation (Lie identityStalkAlgebra)
open AbelianDeformInvariantDifferentialsSupportSquareZero (baseIncl)

universe u

set_option maxHeartbeats 400000 in
/-- On an affine open `W`, a `k`-derivation `E : Γ(W) → Γ(W) ⊗ ω` (with `ω` the
cotangent space at the identity) is determined by the translation clause: if,
for every tangent vector `v`, contracting `E` with `v` gives the translation
derivative of `v`, then `E` is unique (step T7; consumer: step T1,
`mulRight_thickPoint_eq_derivationPoint`).
Source: Hartshorne, *Deformation Theory* (GTM 257, Springer 2010), Lemma 4.5
(two liftings to a square-zero extension differ by a derivation, checked
against source); tangent vectors separate `Γ(W) ⊗ ω` since `ω` is a vector
space. -/
theorem translationDerivation_ext
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom)
    (W : X.left.affineOpens) :
    letI := identityStalkAlgebra X G
    letI := X.hom.sectionsAlgebra W.1
    ∀ E₁ E₂ : Derivation k Γ(X.left, W.1) (Γ(X.left, W.1) ⊗[k] IsLocalRing.CotangentSpace (X.left.presheaf.stalk
        (((G.one (𝟙 (Spec (CommRingCat.of k)))).val).base (IsLocalRing.closedPoint k)))),
      (∀ v : Lie X G, IsTranslationDerivative X G v W.1 (fun f =>
        TensorProduct.rid k Γ(X.left, W.1) (TensorProduct.map LinearMap.id v (E₁ f)))) →
      (∀ v : Lie X G, IsTranslationDerivative X G v W.1 (fun f =>
        TensorProduct.rid k Γ(X.left, W.1) (TensorProduct.map LinearMap.id v (E₂ f)))) →
      E₁ = E₂ :=
  translationDerivation_ext_aux X G W

set_option maxHeartbeats 400000 in
/-- Translating the thick point `(x₀, s)` of `X ×_k Spec (k ⊕ N)` over an affine open `W` by the
tangent point of `ψ : ω → N` gives the point of `Spec (A ⊕ N)` of the derivation `ψ_A ∘ E`, for `E`
with the translation clause; here `A = Γ(W)`, `x₀ : Spec (A ⊕ N) → Spec A → X` is the reduction, and
`s : Spec (A ⊕ N) → Spec (k ⊕ N)` comes from the inclusion `k ⊕ N → A ⊕ N` (step T1; consumers:
`translationDerivation_factor_eq_zero` and `exists_translationDerivation_factor_D`). Source:
Edixhoven–van der Geer–Moonen, *Abelian Varieties* (2011), Ch. III, Prop. 3.15 (invariant
differentials, citation not checked against the text); Hartshorne, *Deformation Theory* (GTM 257,
Springer 2010), Lemma 4.5 (checked against source). -/
theorem mulRight_thickPoint_eq_derivationPoint
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom)
    (W : X.left.affineOpens) :
    letI := identityStalkAlgebra X G
    letI := X.hom.sectionsAlgebra W.1
    ∀ E : Derivation k Γ(X.left, W.1) (Γ(X.left, W.1) ⊗[k] IsLocalRing.CotangentSpace (X.left.presheaf.stalk
        (((G.one (𝟙 (Spec (CommRingCat.of k)))).val).base (IsLocalRing.closedPoint k)))),
      (∀ v : Lie X G, IsTranslationDerivative X G v W.1 (fun f =>
        TensorProduct.rid k Γ(X.left, W.1) (TensorProduct.map LinearMap.id v (E f)))) →
      ∀ (N : Type u) [AddCommGroup N] [Module Γ(X.left, W.1) N] [Module Γ(X.left, W.1)ᵐᵒᵖ N]
        [IsCentralScalar Γ(X.left, W.1) N] [SMulCommClass Γ(X.left, W.1) Γ(X.left, W.1)ᵐᵒᵖ N]
        [Module k N] [Module kᵐᵒᵖ N] [IsCentralScalar k N] [IsScalarTower k Γ(X.left, W.1) N]
        [IsScalarTower k Γ(X.left, W.1)ᵐᵒᵖ N] (ψ : IsLocalRing.CotangentSpace (X.left.presheaf.stalk
        (((G.one (𝟙 (Spec (CommRingCat.of k)))).val).base (IsLocalRing.closedPoint k))) →ₗ[k] N)
        (g : Spec (CommRingCat.of (TrivSqZeroExt Γ(X.left, W.1) N)) ⟶
          pullback X.hom (SquareZero.toBase k N)),
        g ≫ pullback.fst X.hom (SquareZero.toBase k N) =
            Spec.map (CommRingCat.ofHom (algebraMap Γ(X.left, W.1) (TrivSqZeroExt Γ(X.left, W.1) N))) ≫
              W.2.fromSpec →
        g ≫ pullback.snd X.hom (SquareZero.toBase k N) =
            Spec.map (CommRingCat.ofHom (baseIncl : TrivSqZeroExt k N →ₐ[k]
              TrivSqZeroExt Γ(X.left, W.1) N).toRingHom) →
        g ≫ G.mulRight (SquareZero.toBase k N) ⟨(tangentPointOf X G N ψ).val,
            (tangentPointOf X G N ψ).property.1⟩ =
          Spec.map (CommRingCat.ofHom (derivationAlgHom
            ((ψ.liftBaseChange Γ(X.left, W.1)).compDer E)).toRingHom) ≫ W.2.fromSpec :=
  mulRight_thickPoint_eq_derivationPoint_aux X G W

set_option maxHeartbeats 400000 in
/-- If the translate of the thick point `(x₀, s)` over an affine open by the tangent point of
`ψ : ω → N` is the reduction point `x₀` itself, then `ψ = 0` (step T3: cancellation in the point
group, then the two maps `Spec (k ⊕ N) → X` agree after `s`; consumer:
`translationDerivation_factor_eq_zero`). Source: Edixhoven–van der Geer–Moonen, *Abelian Varieties*
(2011), Ch. III, Prop. 3.15 (invariant differentials, citation not checked against the text); FLT
port at 6e837e75, the coordinate theorem
`Scheme.exists_tangentPoints_equiv_linearMap_cotangentSpace` (naturality of the coordinate
equivalence, checked against source). -/
theorem eq_zero_of_mulRight_thickPoint_eq
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom)
    (W : X.left.affineOpens) :
    letI := identityStalkAlgebra X G
    letI := X.hom.sectionsAlgebra W.1
    ∀ (N : Type u) [AddCommGroup N] [Module Γ(X.left, W.1) N] [Module Γ(X.left, W.1)ᵐᵒᵖ N]
        [IsCentralScalar Γ(X.left, W.1) N] [SMulCommClass Γ(X.left, W.1) Γ(X.left, W.1)ᵐᵒᵖ N]
        [Module k N] [Module kᵐᵒᵖ N] [IsCentralScalar k N] [IsScalarTower k Γ(X.left, W.1) N]
        [IsScalarTower k Γ(X.left, W.1)ᵐᵒᵖ N] (ψ : IsLocalRing.CotangentSpace (X.left.presheaf.stalk
        (((G.one (𝟙 (Spec (CommRingCat.of k)))).val).base (IsLocalRing.closedPoint k))) →ₗ[k] N)
        (g : Spec (CommRingCat.of (TrivSqZeroExt Γ(X.left, W.1) N)) ⟶
          pullback X.hom (SquareZero.toBase k N)),
        g ≫ pullback.fst X.hom (SquareZero.toBase k N) =
            Spec.map (CommRingCat.ofHom (algebraMap Γ(X.left, W.1) (TrivSqZeroExt Γ(X.left, W.1) N))) ≫
              W.2.fromSpec →
        g ≫ pullback.snd X.hom (SquareZero.toBase k N) =
            Spec.map (CommRingCat.ofHom (baseIncl : TrivSqZeroExt k N →ₐ[k]
              TrivSqZeroExt Γ(X.left, W.1) N).toRingHom) →
        g ≫ G.mulRight (SquareZero.toBase k N) ⟨(tangentPointOf X G N ψ).val,
            (tangentPointOf X G N ψ).property.1⟩ =
          Spec.map (CommRingCat.ofHom (algebraMap Γ(X.left, W.1) (TrivSqZeroExt Γ(X.left, W.1) N))) ≫
            W.2.fromSpec →
        ψ = 0 :=
  eq_zero_of_mulRight_thickPoint_eq_aux X G W

set_option maxHeartbeats 400000 in
/-- Uniqueness half of the Yoneda criterion: for `E` with the translation clause on an affine open
`W` and a `k`-linear `ψ : ω → N` into a `Γ(W)`-module, if `ψ_A ∘ E = 0` then `ψ = 0`. Source:
Hartshorne, *Deformation Theory* (GTM 257, Springer 2010), Prop. 3.6 (derivations are maps out of
the differentials, checked against source); Edixhoven–van der Geer–Moonen, *Abelian Varieties*
(2011), Ch. III, Prop. 3.15 (citation not checked against the text). -/
theorem translationDerivation_factor_eq_zero
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom)
    (W : X.left.affineOpens) :
    letI := identityStalkAlgebra X G
    letI := X.hom.sectionsAlgebra W.1
    ∀ E : Derivation k Γ(X.left, W.1) (Γ(X.left, W.1) ⊗[k] IsLocalRing.CotangentSpace (X.left.presheaf.stalk
        (((G.one (𝟙 (Spec (CommRingCat.of k)))).val).base (IsLocalRing.closedPoint k)))),
      (∀ v : Lie X G, IsTranslationDerivative X G v W.1 (fun f =>
        TensorProduct.rid k Γ(X.left, W.1) (TensorProduct.map LinearMap.id v (E f)))) →
      ∀ (N : Type u) [AddCommGroup N] [Module Γ(X.left, W.1) N] [Module k N]
        [IsScalarTower k Γ(X.left, W.1) N] (ψ : IsLocalRing.CotangentSpace (X.left.presheaf.stalk
        (((G.one (𝟙 (Spec (CommRingCat.of k)))).val).base (IsLocalRing.closedPoint k))) →ₗ[k] N),
        (ψ.liftBaseChange Γ(X.left, W.1)).compDer E = 0 → ψ = 0 :=
  translationDerivation_factor_eq_zero_aux X G W

set_option maxHeartbeats 400000 in
/-- Every point of `X` with values in `Spec (A ⊕ N)` given by a derivation
`D : A → N` on an affine open (`A = Γ(W)`) is a translate of the thick point
`(x₀, s)` by a tangent point: there is `ψ : ω → N` with
`(x₀, s) · tangentPointOf ψ = x_D` (step T5a: `x₀⁻¹ · x_D` lands in an affine
neighbourhood of the identity and its ring map factors through
`k ⊕ N → A ⊕ N`; consumer: `exists_translationDerivation_factor_D`).
Source: Edixhoven–van der Geer–Moonen, *Abelian Varieties* (2011), Ch. III,
Prop. 3.15 (citation not checked against the text); Hartshorne, *Deformation Theory* (GTM 257,
Springer 2010), Lemma 4.5 (checked against source). -/
theorem exists_mulRight_thickPoint_eq_derivationPoint
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom)
    (W : X.left.affineOpens) :
    letI := identityStalkAlgebra X G
    letI := X.hom.sectionsAlgebra W.1
    ∀ (N : Type u) [AddCommGroup N] [Module Γ(X.left, W.1) N] [Module Γ(X.left, W.1)ᵐᵒᵖ N]
        [IsCentralScalar Γ(X.left, W.1) N] [SMulCommClass Γ(X.left, W.1) Γ(X.left, W.1)ᵐᵒᵖ N]
        [Module k N] [Module kᵐᵒᵖ N] [IsCentralScalar k N] [IsScalarTower k Γ(X.left, W.1) N]
        [IsScalarTower k Γ(X.left, W.1)ᵐᵒᵖ N] (D : Derivation k Γ(X.left, W.1) N)
        (g : Spec (CommRingCat.of (TrivSqZeroExt Γ(X.left, W.1) N)) ⟶
          pullback X.hom (SquareZero.toBase k N)),
        g ≫ pullback.fst X.hom (SquareZero.toBase k N) =
            Spec.map (CommRingCat.ofHom (algebraMap Γ(X.left, W.1) (TrivSqZeroExt Γ(X.left, W.1) N))) ≫
              W.2.fromSpec →
        g ≫ pullback.snd X.hom (SquareZero.toBase k N) =
            Spec.map (CommRingCat.ofHom (baseIncl : TrivSqZeroExt k N →ₐ[k]
              TrivSqZeroExt Γ(X.left, W.1) N).toRingHom) →
        ∃ ψ : IsLocalRing.CotangentSpace (X.left.presheaf.stalk
        (((G.one (𝟙 (Spec (CommRingCat.of k)))).val).base (IsLocalRing.closedPoint k))) →ₗ[k] N,
          g ≫ G.mulRight (SquareZero.toBase k N) ⟨(tangentPointOf X G N ψ).val,
            (tangentPointOf X G N ψ).property.1⟩ =
            Spec.map (CommRingCat.ofHom (derivationAlgHom D).toRingHom) ≫ W.2.fromSpec :=
  exists_mulRight_thickPoint_eq_derivationPoint_aux X G W

set_option maxHeartbeats 400000 in
/-- Existence half of the Yoneda criterion: for `E` with the translation clause
on an affine open `W`, the universal derivation factors through `E`, that is
`D = ψ_A ∘ E` for some `k`-linear `ψ : ω → Ω[Γ(W)⁄k]` (step T5; consumer:
`kaehlerLift_bijective_of_isTranslationDerivative`).
Source: Hartshorne, *Deformation Theory* (GTM 257, Springer 2010), Prop. 3.6
(checked against source); Edixhoven–van der Geer–Moonen, *Abelian Varieties*
(2011), Ch. III, Prop. 3.15 (citation not checked against the text). -/
theorem exists_translationDerivation_factor_D
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (G : RelativeGroupLaw k X.hom)
    (W : X.left.affineOpens) :
    letI := identityStalkAlgebra X G
    letI := X.hom.sectionsAlgebra W.1
    ∀ E : Derivation k Γ(X.left, W.1) (Γ(X.left, W.1) ⊗[k] IsLocalRing.CotangentSpace (X.left.presheaf.stalk
        (((G.one (𝟙 (Spec (CommRingCat.of k)))).val).base (IsLocalRing.closedPoint k)))),
      (∀ v : Lie X G, IsTranslationDerivative X G v W.1 (fun f =>
        TensorProduct.rid k Γ(X.left, W.1) (TensorProduct.map LinearMap.id v (E f)))) →
      ∃ ψ : IsLocalRing.CotangentSpace (X.left.presheaf.stalk
        (((G.one (𝟙 (Spec (CommRingCat.of k)))).val).base (IsLocalRing.closedPoint k))) →ₗ[k] Ω[Γ(X.left, W.1)⁄k],
        (ψ.liftBaseChange Γ(X.left, W.1)).compDer E = KaehlerDifferential.D k Γ(X.left, W.1) :=
  exists_translationDerivation_factor_D_aux X G W

set_option maxHeartbeats 400000 in
/-- For a scheme locally of finite type over a field `k` and a `k`-rational point, the cotangent
space of the local ring at the point is finite-dimensional over `k` (step A0; consumer: the assembly
of `translation_trivializes_derivationPresheaf_exp`). Source: Atiyah–Macdonald, *Introduction to
Commutative Algebra* (1969), Ch. 11, Cor. 11.15 (the cotangent space of a Noetherian local ring,
citation not checked against the text). -/
theorem finiteDimensional_cotangentSpace_of_section
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) [LocallyOfFiniteType X.hom]
    (pt : Spec (CommRingCat.of k) ⟶ X.left) (hpt : pt ≫ X.hom = 𝟙 (Spec (CommRingCat.of k))) :
    letI : Algebra k (X.left.presheaf.stalk (pt.base (IsLocalRing.closedPoint k))) :=
      ((X.left.presheaf.germ ⊤ (pt.base (IsLocalRing.closedPoint k)) trivial).hom.comp
        (X.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)).toAlgebra
    FiniteDimensional k (IsLocalRing.CotangentSpace
      (X.left.presheaf.stalk (pt.base (IsLocalRing.closedPoint k)))) :=
  finiteDimensional_cotangentSpace_of_section_aux X pt hpt

set_option maxHeartbeats 400000 in
/-- An isomorphism `e : Ω[A⁄k] ≅ A ⊗ C` with `C` finite-dimensional gives a
`k`-linear isomorphism from `A ⊗ C^∨` to the `k`-derivations `A → A ⊗ k`
sending `f ⊗ v` to `g ↦ f · v(e(d g))` (step A1; consumer: the assembly of
`translation_trivializes_derivationPresheaf_exp`).
Source: Hartshorne, *Deformation Theory* (GTM 257, Springer 2010), Prop. 3.6
(derivations are maps out of the differentials, checked against source);
`Hom_A(A ⊗ C, A) = Hom_k(C, A) = A ⊗ C^∨` for finite-dimensional `C`. -/
theorem exists_derivation_tensor_dual_equiv
    {k A C : Type u} [Field k] [CommRing A] [Algebra k A] [AddCommGroup C] [Module k C]
    [FiniteDimensional k C] (e : Ω[A⁄k] ≃ₗ[A] A ⊗[k] C) :
    ∃ Φ : A ⊗[k] (C →ₗ[k] k) ≃ₗ[k] Derivation k A (A ⊗[k] k),
      ∀ (f : A) (v : C →ₗ[k] k) (g : A),
        TensorProduct.rid k A (Φ (f ⊗ₜ[k] v) g) =
          f * TensorProduct.rid k A
            (TensorProduct.map LinearMap.id v (e (KaehlerDifferential.D k A g))) :=
  exists_derivation_tensor_dual_equiv_aux e

set_option maxHeartbeats 400000 in
/-- If two maps `e`, `e'` on the Kähler differentials of `W' ≤ W` are compatible
with restriction (clause 1 of `kaehlerDifferential_affine_equiv_invariant`),
then the derivations `g ↦ f · v(e(d g))` on `W` and
`g ↦ f|W' · v(e'(d g))` on `W'` are compatible with restriction of the ideal
coefficient (step A2; consumer: the assembly of
`translation_trivializes_derivationPresheaf_exp`, through the hypothesis of
`exists_derivationPresheaf_iso_of_affine`).
Source: Hartshorne, *Algebraic Geometry* (GTM 52, Springer 1977), Ch. II, §8
(sheaf of differentials and restriction, citation not checked against the text). -/
theorem restrictIdealCoefficient_translationFormula
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (C : Type u) [AddCommGroup C]
    [Module k C] {W W' : X.left.Opens} (h : W' ≤ W) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W
    letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W'
    ∀ (e : Ω[Γ(X.left, W)⁄k] →ₗ[Γ(X.left, W)] Γ(X.left, W) ⊗[k] C)
      (e' : Ω[Γ(X.left, W')⁄k] →ₗ[Γ(X.left, W')] Γ(X.left, W') ⊗[k] C),
      (∀ f : Γ(X.left, W), e' (KaehlerDifferential.D k _ (Scheme.TwoAffineOpenCover.restrictAlgHom X.hom h f)) =
        TensorProduct.map (Scheme.TwoAffineOpenCover.restrictAlgHom X.hom h).toLinearMap LinearMap.id
          (e (KaehlerDifferential.D k _ f))) →
      ∀ (f : Γ(X.left, W)) (v : C →ₗ[k] k) (δ : AbelianDeformGluing.derivationsAt X.hom k W)
        (δ' : AbelianDeformGluing.derivationsAt X.hom k W'),
        (∀ g, TensorProduct.rid k Γ(X.left, W) (δ g) = f * TensorProduct.rid k Γ(X.left, W)
          (TensorProduct.map LinearMap.id v (e (KaehlerDifferential.D k _ g)))) →
        (∀ g, TensorProduct.rid k Γ(X.left, W') (δ' g) = Scheme.TwoAffineOpenCover.restrictAlgHom X.hom h f *
          TensorProduct.rid k Γ(X.left, W')
            (TensorProduct.map LinearMap.id v (e' (KaehlerDifferential.D k _ g)))) →
        ∀ g : Γ(X.left, W),
          AbelianDeformGluing.restrictIdealCoefficient X.hom k h (δ g) = δ' (Scheme.TwoAffineOpenCover.restrictAlgHom X.hom h g) :=
  restrictIdealCoefficient_translationFormula_aux X C h

set_option maxHeartbeats 400000 in
/-- For affine opens `W' ≤ W`, two `k`-derivations on `Γ(W')` that agree on the
image of `Γ(W)` are equal: `Γ(W) → Γ(W')` is a ring epimorphism with vanishing
relative differentials (step A3a; consumer: `exists_derivationPresheaf_iso_of_affine`).
Source: Hartshorne, *Algebraic Geometry* (GTM 52, Springer 1977), Ch. II,
Prop. 8.2A (differentials of a localization, citation not checked against the text). -/
theorem derivation_ext_of_le_affine
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) {W W' : X.left.Opens}
    (hW : IsAffineOpen W) (hW' : IsAffineOpen W') (h : W' ≤ W) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W
    letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W'
    ∀ (M : Type u) [AddCommGroup M] [Module Γ(X.left, W') M] [Module k M]
      [IsScalarTower k Γ(X.left, W') M] (D₁ D₂ : Derivation k Γ(X.left, W') M),
      (∀ f : Γ(X.left, W), D₁ (Scheme.TwoAffineOpenCover.restrictAlgHom X.hom h f) = D₂ (Scheme.TwoAffineOpenCover.restrictAlgHom X.hom h f)) → D₁ = D₂ :=
  derivation_ext_of_le_affine_aux X hW hW' h

set_option maxHeartbeats 400000 in
/-- A family of `k`-linear isomorphisms `Γ(W) ⊗ L ≅ derivationsAt W` over the
affine opens, compatible with restriction on pure tensors and with `L`
finite-dimensional, glues to an isomorphism of presheaves from the derivation
presheaf to `structureSections X ⊗ L` that agrees with the family on each
affine open (step A3b; consumer: the assembly of
`translation_trivializes_derivationPresheaf_exp`).
Source: Hartshorne, *Algebraic Geometry* (GTM 52, Springer 1977), Ch. II,
Ex. 1.22 (gluing sheaves) and Prop. 5.2 (quasi-coherence on affine opens),
citation not checked against the text. -/
theorem exists_derivationPresheaf_iso_of_affine
    {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (L : Type u) [AddCommGroup L]
    [Module k L] [FiniteDimensional k L]
    (Φ : ∀ W : X.left.affineOpens,
      letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W.1
      Γ(X.left, W.1) ⊗[k] L ≃ₗ[k] AbelianDeformGluing.derivationsAt X.hom k W.1) :
    (∀ (W W' : X.left.affineOpens) (h : W'.1 ≤ W.1) (f : Γ(X.left, W.1)) (l : L)
        (g : Γ(X.left, W.1)),
      letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W.1
      letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W'.1
      AbelianDeformGluing.restrictIdealCoefficient X.hom k h (Φ W (f ⊗ₜ[k] l) g) =
        Φ W' (Scheme.TwoAffineOpenCover.restrictAlgHom X.hom h f ⊗ₜ[k] l)
          (Scheme.TwoAffineOpenCover.restrictAlgHom X.hom h g)) →
    ∃ θ : AbelianDeformGluing.derivationPresheaf X.hom k ≅
        AbelianDeformCohomology.structureSections X ⋙
          MonoidalCategory.tensorRight (ModuleCat.of k L),
      ∀ (W : X.left.affineOpens),
        letI := Scheme.TwoAffineOpenCover.algebraOfHom X.hom W.1
        ∀ x : Γ(X.left, W.1) ⊗[k] L,
          ((θ.inv.app (Opposite.op W.1)).hom x).1 ⟨W.1, le_rfl, W.2⟩ = Φ W x :=
  exists_derivationPresheaf_iso_of_affine_aux X L Φ

/-- The zero derivation gives the structure map `A → A ⊕ N`. -/
example {k A N : Type u} [Field k] [CommRing A] [Algebra k A] [AddCommGroup N] [Module k N]
    [Module A N] [Module Aᵐᵒᵖ N] [IsCentralScalar A N] [SMulCommClass A Aᵐᵒᵖ N]
    [IsScalarTower k A N] [IsScalarTower k Aᵐᵒᵖ N] (a : A) :
    (derivationAlgHom (0 : Derivation k A N) a).snd = 0 := by
  rw [snd_derivationAlgHom]
  rfl


#print axioms translationDerivation_ext
#print axioms mulRight_thickPoint_eq_derivationPoint
#print axioms eq_zero_of_mulRight_thickPoint_eq
#print axioms translationDerivation_factor_eq_zero
#print axioms exists_mulRight_thickPoint_eq_derivationPoint
#print axioms exists_translationDerivation_factor_D
#print axioms finiteDimensional_cotangentSpace_of_section
#print axioms exists_derivation_tensor_dual_equiv
#print axioms restrictIdealCoefficient_translationFormula
#print axioms derivation_ext_of_le_affine
#print axioms exists_derivationPresheaf_iso_of_affine

end HodgeLean.Foundations.Library.Families.AbelianDeformInvariantDifferentials
