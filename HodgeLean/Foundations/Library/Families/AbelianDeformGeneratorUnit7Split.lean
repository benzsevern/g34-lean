module

public import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7Homology
public import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7SplitProofs

/-! # The Unit 7 transport split

One-step statements behind `invariant_degreeOne_cech_transport_aux`: the Lie
coefficients of the augmentation coordinates (S1), the comparison faces for a group
endomorphism of the closed fibre (S2), degree-`n` homology of the coefficient functor
(S3), and the joint coordinates of every `InvariantDefectCoordinates` after a common
refinement (S4). The degree-one summands of a composite defect behind
`invariant_degreeOne_composite_defect_aux` (S5).
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformGenerator

open AbelianDeformGluing AbelianDeformMorphism
open Stacks.CategoryTheory.CechComplex (inter)
open AbelianDeformCohomology (CechPullback structureCech)
open AbelianDeformPolarisation (Lie tangentPoint)
open AbelianDeformUnpolarized (AugmentationDerivationCoordinates)
open AbelianDeformUnpolarized.AbelianDeformTangentCoordinates (coefficientFunctor
  DerivationCoordinateFamily AlongCoordinateFamily IsDerivationTensorCoordinates
  IsAlongTensorCoordinates derivationCechIso morphismCechIso)

universe u

attribute [local instance 1100] Preorder.smallCategory

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)
local notation "BC[" ρ "]" => Over.pullback (σ[AlgHom.toRingHom ρ])
local notation "CM[" f ";" π ";" j ";" F "]" =>
  morphismCech (p := f ≫ σ[π]) (q := f ≫ σ[π]) j (RingHom.ker π) F
local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom
local notation "cechπ" => Stacks.CategoryTheory.CechComplex.π

/-- On an affine neighbourhood of the identity, the coefficient module of the augmentation
derivation coordinates is the Lie space tensored with the ideal. On a pure tensor, evaluation is the
epsilon coefficient of the section at the chosen tangent point. Source: G34 v1.5 §2.1 (moduli
setting, checked against source); SGA 3, Exp. II, 4.11 (invariant differentials of a group scheme,
citation not checked against the text). -/
theorem exists_lie_coefficients_equiv
    {k S : Type u} [Field k] [CommRing S] [Algebra k S] (I : Ideal S)
    (X₀ : CommGrp (Over (Spec (CommRingCat.of k)))) [LocallyOfFiniteType X₀.X.hom]
    {U : X₀.X.left.Opens} (hU : IsAffineOpen U)
    (ε : letI := sectionAlg X₀.X.hom U; Γ(X₀.X.left, U) →ₐ[k] k)
    (hunit : letI := sectionAlg X₀.X.hom U
      ∀ (A : Type u) [CommRing A] [Algebra k A],
        letI := AbelianDeformUnpolarized.AbelianDeformAffineCoordinatesProofs.commGroupOfPoints
          (AbelianDeformUnpolarized.AbelianDeformAffineCoordinatesProofs.affineOver k A) X₀
        AbelianDeformUnpolarized.AbelianDeformAffineCoordinatesProofs.affineOverMap
            ((Algebra.ofId k A).comp ε) ≫
          AbelianDeformUnpolarized.AbelianDeformAffineCoordinatesProofs.affineOpenOver X₀.X hU = 1)
    (coordinates : letI := sectionAlg X₀.X.hom U
      AugmentationDerivationCoordinates (I := I) ε) :
    letI := sectionAlg X₀.X.hom U
    let L := AbelianDeformGeneratorUnit7Tangent.groupLaw X₀.X
    ∃ eL : (Lie X₀.X L ⊗[k] I) ≃ₗ[k] coordinates.coefficients,
      ∀ (v : Lie X₀.X L) (i : I) (x : Γ(X₀.X.left, U)),
        ∃ hx : ⊤ ≤ (tangentPoint X₀.X L v).1 ⁻¹ᵁ U,
          coordinates.evaluate x (eL (v ⊗ₜ i)) =
            ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber k))).hom.hom
              (((tangentPoint X₀.X L v).1.appLE U ⊤ hx).hom x)).snd • i :=
  exists_lie_coefficients_equiv_aux I X₀ hU ε hunit coordinates

/-- For a group endomorphism `m₀` of the closed fibre covering `m`, the coordinate isomorphisms
carry the source comparison map to refinement followed by the Lie differential of `m₀` on the
coefficients, and the target comparison map to the Čech pullback along `m₀`. This is the general
form of `closedFibreCech_doubling_faces`. Source: G34 v1.5 §2.1 (moduli setting, checked against
source); SGA 3, Exp. II, 4.11 (invariant differentials of a group scheme, citation not checked
against the text). -/
theorem closedFibreCech_endomorphism_faces
    {k S : Type u} [Field k] [CommRing S] [Algebra k S]
    (ρ : S →ₐ[k] k) (I : Ideal S) (hI : I * RingHom.ker ρ.toRingHom = ⊥)
    (X₀ : CommGrp (Over (Spec (CommRingCat.of k)))) {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of S)) (φ : X₀.X.left ⟶ X)
    (hφ : IsPullback φ X₀.X.hom p (σ[(ρ : S →+* k)]))
    [X₀.X.left.IsSeparated] (m : X ⟶ X) (hm : m ≫ p = p)
    (m₀ : X₀.X ⟶ X₀.X) [IsMonHom m₀] (hm₀ : m₀.left ≫ φ = φ ≫ m)
    {K : X.OrderedAffineCover} (F : MorphismCover m K K)
    (hAffine : ∀ U : X.Opens, IsAffineOpen U → IsAffineOpen (φ ⁻¹ᵁ U))
    (T : ComparisonMaps (p := p) (q := p) m hm I F)
    (refinement : CechPullback (𝟙 X₀.X)
      (AbelianDeformUnpolarized.AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine K)
      (AbelianDeformUnpolarized.AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine
        F.cover))
    (pullback : CechPullback m₀
      (AbelianDeformUnpolarized.AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine K)
      (AbelianDeformUnpolarized.AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine
        F.cover))
    (hrefinement : refinement.chart = F.source.index) (hpullback : pullback.chart = F.target)
    {U : X₀.X.left.Opens} (hU : IsAffineOpen U)
    (ε : letI := sectionAlg X₀.X.hom U; Γ(X₀.X.left, U) →ₐ[k] k)
    (hunit : letI := sectionAlg X₀.X.hom U
      ∀ (A : Type u) [CommRing A] [Algebra k A],
        letI := AbelianDeformUnpolarized.AbelianDeformAffineCoordinatesProofs.commGroupOfPoints
          (AbelianDeformUnpolarized.AbelianDeformAffineCoordinatesProofs.affineOver k A) X₀
        AbelianDeformUnpolarized.AbelianDeformAffineCoordinatesProofs.affineOverMap
            ((Algebra.ofId k A).comp ε) ≫
          AbelianDeformUnpolarized.AbelianDeformAffineCoordinatesProofs.affineOpenOver X₀.X hU = 1)
    (coordinates : letI := sectionAlg X₀.X.hom U
      AugmentationDerivationCoordinates (I := I) ε)
    (e : letI := sectionAlg X₀.X.hom U
      DerivationCoordinateFamily (ρ : S →+* k) coordinates.coefficients X₀.X p I φ)
    (he : IsDerivationTensorCoordinates ρ I X₀ p φ hU ε hunit coordinates e)
    (e' : letI := sectionAlg X₀.X.hom U
      AlongCoordinateFamily (ρ : S →+* k) coordinates.coefficients X₀.X p I φ m)
    (he' : IsAlongTensorCoordinates ρ I X₀ p φ m m₀ hU ε hunit coordinates e')
    (eL : letI := sectionAlg X₀.X.hom U
      (Lie X₀.X (AbelianDeformGeneratorUnit7Tangent.groupLaw X₀.X) ⊗[k] I) ≃ₗ[k]
        coordinates.coefficients)
    (heL : letI := sectionAlg X₀.X.hom U
      let L := AbelianDeformGeneratorUnit7Tangent.groupLaw X₀.X
      ∀ (v : Lie X₀.X L) (i : I) (x : Γ(X₀.X.left, U)),
        ∃ hx : ⊤ ≤ (tangentPoint X₀.X L v).1 ⁻¹ᵁ U,
          coordinates.evaluate x (eL (v ⊗ₜ i)) =
            ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber k))).hom.hom
              (((tangentPoint X₀.X L v).1.appLE U ⊤ hx).hom x)).snd • i) :
    letI := sectionAlg X₀.X.hom U
    let E := (coefficientFunctor (ρ : S →+* k) coordinates.coefficients).mapHomologicalComplex
      (ComplexShape.up ℕ)
    let D : coordinates.coefficients ⟶ coordinates.coefficients := ModuleCat.ofHom
      (eL.toLinearMap ∘ₗ
        (AbelianDeformGeneratorUnit7Tangent.tangentDifferential m₀ (MonObj.one_comp m₀)).rTensor I ∘ₗ
          eL.symm.toLinearMap)
    let τ := NatTrans.mapHomologicalComplex (Functor.whiskerRight
      ((MonoidalCategory.tensoringRight (ModuleCat.{u} k)).map D)
      (ModuleCat.restrictScalars (ρ : S →+* k))) (ComplexShape.up ℕ)
    let eC := derivationCechIso (ρ : S →+* k) coordinates.coefficients X₀.X p I φ hAffine K e
      he.natural
    let eD := morphismCechIso (ρ : S →+* k) coordinates.coefficients X₀.X p I φ hAffine m F e'
      he'.natural
    T.source ≫ eD.hom = eC.hom ≫ E.map refinement.cochain ≫ τ.app _ ∧
      T.target ≫ eD.hom = eC.hom ≫ E.map pullback.cochain :=
  closedFibreCech_endomorphism_faces_aux ρ I hI X₀ p φ hφ m hm m₀ hm₀ F hAffine T refinement
    pullback hrefinement hpullback hU ε hunit coordinates e he e' he' eL heL

/-- Every family of joint defect coordinates is the composite of the along-coordinate isomorphism,
the homology comparison, and the Lie identification of the coefficients, once both sides are pulled
back to a common refinement of the closed-fibre covers. Source: G34 v1.5 §2.1 (moduli setting,
checked against source); The Stacks Project (2026), §20.15, Lemma 20.15.1, Tag 01FD (refinement,
checked against source). -/
theorem invariantDefectCoordinates_refine_eq
    {k R' R : Type u} [Field k] [CharZero k] [CommRing R'] [CommRing R]
    [Algebra k R'] [Algebra k R] (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k)
    (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    (X : Over (Spec (CommRingCat.of R))) [GrpObj X] [IsCommMonObj X]
    [Smooth X.hom] [IsProper X.hom] [GeometricallyIntegral X.hom]
    (K : X.left.OrderedAffineCover) (coord : InvariantDefectCoordinates π ρ X K) :
    letI : GrpObj (BC[ρ].obj X) := Functor.grpObjObj (F := BC[ρ]) (G := X)
    letI : IsCommMonObj (BC[ρ].obj X) := Functor.isCommMonObj_obj (F := BC[ρ]) (M := X)
    let X₀ : CommGrp (Over (Spec (CommRingCat.of k))) := { X := BC[ρ].obj X }
    let φ : X₀.X.left ⟶ X.left := pullback.fst X.hom σ[(ρ : R →+* k)]
    let p := X.hom ≫ σ[(π : R' →+* R)]
    let I := RingHom.ker (π : R' →+* R)
    let ρ' : R' →ₐ[k] k := ρ.comp π
    ∀ [X₀.X.left.IsSeparated]
      (hAffine : ∀ V : X.left.Opens, IsAffineOpen V → IsAffineOpen (φ ⁻¹ᵁ V))
      {U : X₀.X.left.Opens} (hU : IsAffineOpen U)
      (ε : letI := sectionAlg X₀.X.hom U; Γ(X₀.X.left, U) →ₐ[k] k)
      (hunit : letI := sectionAlg X₀.X.hom U
        ∀ (A : Type u) [CommRing A] [Algebra k A],
          letI := AbelianDeformUnpolarized.AbelianDeformAffineCoordinatesProofs.commGroupOfPoints
            (AbelianDeformUnpolarized.AbelianDeformAffineCoordinatesProofs.affineOver k A) X₀
          AbelianDeformUnpolarized.AbelianDeformAffineCoordinatesProofs.affineOverMap
              ((Algebra.ofId k A).comp ε) ≫
            AbelianDeformUnpolarized.AbelianDeformAffineCoordinatesProofs.affineOpenOver X₀.X hU = 1)
      (coordinates : letI := sectionAlg X₀.X.hom U
        AugmentationDerivationCoordinates (I := I) ε)
      (eL : letI := sectionAlg X₀.X.hom U
        (Lie X₀.X (AbelianDeformGeneratorUnit7Tangent.groupLaw X₀.X) ⊗[k] I) ≃ₗ[k]
          coordinates.coefficients)
      (heL : letI := sectionAlg X₀.X.hom U
        let L := AbelianDeformGeneratorUnit7Tangent.groupLaw X₀.X
        ∀ (v : Lie X₀.X L) (i : I) (x : Γ(X₀.X.left, U)),
          ∃ hx : ⊤ ≤ (tangentPoint X₀.X L v).1 ⁻¹ᵁ U,
            coordinates.evaluate x (eL (v ⊗ₜ i)) =
              ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber k))).hom.hom
                (((tangentPoint X₀.X L v).1.appLE U ⊤ hx).hom x)).snd • i)
      (eH : letI := sectionAlg X₀.X.hom U
        ∀ C : CochainComplex (ModuleCat.{u} k) ℕ,
        (((coefficientFunctor (ρ' : R' →+* k) coordinates.coefficients).mapHomologicalComplex
          (ComplexShape.up ℕ)).obj C).homology 1 ≃+ (C.homology 1 ⊗[k] coordinates.coefficients))
      (heH : letI := sectionAlg X₀.X.hom U
        ∀ (C : CochainComplex (ModuleCat.{u} k) ℕ)
        (w : (((coefficientFunctor (ρ' : R' →+* k) coordinates.coefficients).mapHomologicalComplex
          (ComplexShape.up ℕ)).obj C).cycles 1) (z : C.cycles 1) (t : coordinates.coefficients),
        ((((coefficientFunctor (ρ' : R' →+* k) coordinates.coefficients).mapHomologicalComplex
          (ComplexShape.up ℕ)).obj C).iCycles 1).hom w =
            (show ((((coefficientFunctor (ρ' : R' →+* k) coordinates.coefficients).mapHomologicalComplex
              (ComplexShape.up ℕ)).obj C).X 1 : Type u) from (C.iCycles 1).hom z ⊗ₜ[k] t) →
          eH C (((((coefficientFunctor (ρ' : R' →+* k) coordinates.coefficients).mapHomologicalComplex
            (ComplexShape.up ℕ)).obj C).homologyπ 1).hom w) = (C.homologyπ 1).hom z ⊗ₜ[k] t)
      (j : X ⟶ X) [IsMonHom j] (F : MorphismCover j.left K K)
      (e' : letI := sectionAlg X₀.X.hom U
        AlongCoordinateFamily (ρ' : R' →+* k) coordinates.coefficients X₀.X p I φ j.left)
      (he' : IsAlongTensorCoordinates ρ' I X₀ p φ j.left (BC[ρ].map j) hU ε hunit coordinates e')
      {K₀ J₀ : X₀.X.left.OrderedAffineCover}
      (Q₁ : CechPullback (𝟙 X₀.X)
        (AbelianDeformUnpolarized.AbelianDeformClosedFibreProofs.preimageOrderedAffineCover φ hAffine
          F.cover) J₀)
      (Q₂ : CechPullback (𝟙 X₀.X) K₀ J₀)
      (x : (CM[X.hom; (π : R' →+* R); j.left; F]).homology 1),
      letI := sectionAlg X₀.X.hom U
      TensorProduct.map (TensorProduct.map (Q₂.onH 1) LinearMap.id) LinearMap.id
          (coord.equiv j F K₀ x) =
        TensorProduct.map (TensorProduct.map (Q₁.onH 1) LinearMap.id) LinearMap.id
          ((TensorProduct.assoc k _ _ _).symm (eL.symm.toLinearMap.lTensor _
            (eH _ ((HomologicalComplex.homologyMap
              (morphismCechIso (ρ' : R' →+* k) coordinates.coefficients X₀.X p I φ hAffine j.left F e'
                he'.natural).hom 1).hom x)))) :=
  invariantDefectCoordinates_refine_eq_aux π ρ hπ hsmall X K coord

/-- The two summands of a composite defect transport to the coherent pullback and the
Lie differential of the defect class of `j`: the summand with pulled-back coefficients
goes to the coherent factor, the precomposed summand to the Lie factor.
Source: G34 v1.5 §2.1 (moduli setting, checked against source). -/
theorem invariant_degreeOne_composite_summands
    {k R' R : Type u} [Field k] [CharZero k] [CommRing R'] [CommRing R]
    [Algebra k R'] [Algebra k R] (π : R' →ₐ[k] R) (ρ : R →ₐ[k] k)
    (hπ : Function.Surjective π)
    (hsmall : RingHom.ker (π : R' →+* R) * RingHom.ker (ρ.comp π : R' →+* k) = ⊥)
    (X : Over (Spec (CommRingCat.of R))) [GrpObj X] [IsCommMonObj X]
    [Smooth X.hom] [IsProper X.hom] [GeometricallyIntegral X.hom]
    (K₀ : (BC[ρ].obj X).left.OrderedAffineCover) (ops : DegreeOneEndomorphismOperators ρ X K₀)
    (j : X ⟶ X) [IsMonHom j] {K : X.left.OrderedAffineCover}
    (F : MorphismCover j.left K K) (H : MorphismCover j.left F.cover F.cover)
    (coord : InvariantDefectCoordinates π ρ X K)
    (hj : j.left ≫ (X.hom ≫ σ[(π : R' →+* R)]) = X.hom ≫ σ[(π : R' →+* R)]) :
    letI : HasProducts.{u} (ModuleCat.{u} R') :=
      fun D => ModuleCat.hasLimitsOfShape (J := Discrete D) (R := R')
    let p := X.hom ≫ σ[(π : R' →+* R)]
    let I := RingHom.ker (π : R' →+* R)
    let J : MorphismCover (j ≫ j).left K K := compositeMorphismCover F F H
    let M := CM[X.hom; (π : R' →+* R); j.left; F]
    let N := CM[X.hom; (π : R' →+* R); (j ≫ j).left; J]
    let B := derivationsAlongPresheaf (p := p) (q := p) (j ≫ j).left I
    let C := derivationsAlongPresheaf (p := p) (q := p) j.left I
    ∀ (z : M.cycles 1) (v' w' : N.cycles 1),
      (∀ (s : Fin 2 → H.cover.ι) (P : AffinePair (j ≫ j).left (inter J.opens s))
        (U : X.left.Opens) (hU : U ≤ P.source)
        (Q : CompositeAffinePair j.left (inter F.opens (H.source.index ∘ s))
          (inter F.opens (H.target ∘ s)) U P.target) (a : Γ(X.left, P.target)),
        let d := (cechπ J.opens B 1 s).hom
        let c := (cechπ F.opens C 1 (H.target ∘ s)).hom ((M.iCycles 1).hom z)
        let b := (cechπ F.opens C 1 (H.source.index ∘ s)).hom ((M.iCycles 1).hom z)
        restrictIdealCoefficient p I hU (((d ((N.iCycles 1).hom v')).val P).val a) =
            (compositionPullback hj I Q c).val a ∧
          restrictIdealCoefficient p I hU (((d ((N.iCycles 1).hom w')).val P).val a) =
            (compositionPrecompose hj I Q b).val a) →
      let o := coord.equiv j F K₀ ((M.homologyπ 1).hom z)
      coord.equiv (j ≫ j) J K₀ ((N.homologyπ 1).hom v') =
          TensorProduct.map (TensorProduct.map (ops.coherent j) LinearMap.id) LinearMap.id o ∧
        coord.equiv (j ≫ j) J K₀ ((N.homologyπ 1).hom w') =
          TensorProduct.map (TensorProduct.map LinearMap.id (ops.lie j)) LinearMap.id o :=
  invariant_degreeOne_composite_summands_aux π ρ hπ hsmall X K₀ ops j F H coord hj

#print axioms exists_lie_coefficients_equiv
#print axioms closedFibreCech_endomorphism_faces
#print axioms invariantDefectCoordinates_refine_eq
#print axioms invariant_degreeOne_composite_summands

end HodgeLean.Foundations.Library.Families.AbelianDeformGenerator
