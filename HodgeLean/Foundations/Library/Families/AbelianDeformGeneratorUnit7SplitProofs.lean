module

public import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7Defs
public import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7Tangent
public import HodgeLean.Foundations.Library.Families.AbelianDeformTangentCoordinates
import all HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7HomologyProofs
import HodgeLean.Foundations.Library.Families.AbelianDeformTwistNormalization
import HodgeLean.Foundations.Library.Families.AbelianDeformTwistNormalizationStepsProofs
import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorFacesSteps
import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorPackagingSteps
import all HodgeLean.Foundations.Library.Families.AbelianDeformAffineCoordinatesProofs
import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7PureProofs
import HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7SplitSteps
import HodgeLean.Foundations.Library.Families.AbelianDeformTangentCoordinatesIsoChecks
import all HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorChartChange
import all HodgeLean.Foundations.Library.Families.AbelianDeformClosedFibreProofs
import all HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorComposition
import all HodgeLean.Foundations.Library.Families.AbelianDeformGeneratorUnit7TransportProofs
import HodgeLean.Foundations.Library.Families.AbelianDeformDoublingComparison

/-! # Proofs for the Unit 7 transport split

One-step statements behind `invariant_degreeOne_cech_transport_aux`: the Lie
coefficients of the augmentation coordinates (S1), the comparison faces for a group
endomorphism of the closed fibre (S2), degree-`n` homology of the coefficient functor
(S3), and the joint coordinates of every `InvariantDefectCoordinates` after a common
refinement (S4). The degree-one summands of a composite defect behind
`invariant_degreeOne_composite_defect_aux` (S5).
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory CategoryTheory.MonObj TensorProduct

namespace HodgeLean.Foundations.Library.Families.AbelianDeformGenerator

open AbelianDeformGluing AbelianDeformMorphism
open Stacks.CategoryTheory.CechComplex (inter)
open AbelianDeformCohomology (CechPullback structureCech)
open AbelianDeformPolarisation (Lie tangentPoint)
open AbelianDeformUnpolarized (AugmentationDerivationCoordinates)
open AbelianDeformUnpolarized.AbelianDeformAffineCoordinatesProofs
  (affineOver affineOverMap affineOpenOver commGroupOfPoints translatedAffineChartCoordinates
    translatedAffineChartCoordinates_natural translatedAffineChartCoordinates_bijective)
open AbelianDeformUnpolarized.AbelianDeformAffineMonHomSteps
  (exists_translatedAffineChartCoordinates_monHom)
open AbelianDeformUnpolarized.AbelianDeformTangentCoordinates (coefficientFunctor
  DerivationCoordinateFamily AlongCoordinateFamily IsDerivationTensorCoordinates
  IsAlongTensorCoordinates derivationCechIso morphismCechIso inter_opens_le_preimage
  preimage_inter_opens_fst)
open AbelianDeformUnpolarized.AbelianDeformTangentCoordinatesIsoChecks (morphismCechIso_hom_f_comp_π)
open AbelianDeformUnpolarized.AbelianDeformTwistNormalization
  (exists_coefficients_iso_lie_rTensor_tangentPoint)
open AbelianDeformUnpolarized.AbelianDeformTwistNormalization.AbelianDeformTwistNormalizationStepsProofs
  (top_le_tangentPoint_preimage)
open AbelianDeformUnpolarized.AbelianDeformGeneratorFacesSteps
  (IsCoefficientDifferential closedFibreCech_generator_faces)
open AbelianDeformUnpolarized.AbelianDeformGeneratorPackagingSteps
  (exists_isCoefficientDifferential_of_isMonHom)

universe u

attribute [local instance 1100] Preorder.smallCategory

local notation "σ[" π "]" => Spec.map (CommRingCat.ofHom π)
local notation "BC[" ρ "]" => Over.pullback (σ[AlgHom.toRingHom ρ])
local notation "CM[" f ";" π ";" j ";" F "]" =>
  morphismCech (p := f ≫ σ[π]) (q := f ≫ σ[π]) j (RingHom.ker π) F
local notation "sectionAlg" => Scheme.TwoAffineOpenCover.algebraOfHom
local notation "sectionRes" => Scheme.TwoAffineOpenCover.restrictAlgHom
local notation "cechπ" => Stacks.CategoryTheory.CechComplex.π
local macro "fibreGroup[" G:term ", " L:term ", " h:term "]" : term =>
  `(@CommGrp.mk _ _ _ _ (Over.mk ($G).hom) ($L).grpObjOverMk $h)

theorem exists_lie_coefficients_equiv_aux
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
              (((tangentPoint X₀.X L v).1.appLE U ⊤ hx).hom x)).snd • i := by
  let _ := sectionAlg X₀.X.hom U
  intro L
  have hcomm : letI := L.grpObjOverMk; IsCommMonObj (Over.mk X₀.X.hom) :=
    L.isCommMonObj_grpObjOverMk_iff_mul_comm.mpr fun t x y =>
      @GoodReductionJacobian.relativeGroupLawOfGrpObj_mul_comm_of_isCommMonObj k _ _ X₀.X.hom
        X₀.grp X₀.comm _ t x y
  have hη := groupLaw_grpObjOverMk_one X₀.X
  have hunit' : ∀ (A : Type u) [CommRing A] [Algebra k A],
      letI := AbelianDeformUnpolarized.AbelianDeformAffineCoordinatesProofs.commGroupOfPoints
        (AbelianDeformUnpolarized.AbelianDeformAffineCoordinatesProofs.affineOver k A)
        (fibreGroup[X₀.X, L, hcomm])
      AbelianDeformUnpolarized.AbelianDeformAffineCoordinatesProofs.affineOverMap
          ((Algebra.ofId k A).comp ε) ≫
        AbelianDeformUnpolarized.AbelianDeformAffineCoordinatesProofs.affineOpenOver
          (fibreGroup[X₀.X, L, hcomm]).X hU = 1 := by
    intro A _ _
    have h := hunit A
    change _ = CartesianMonoidalCategory.toUnit _ ≫ L.grpObjOverMk.one
    rw [hη]
    exact h
  obtain ⟨c, -, hc⟩ :=
    exists_coefficients_iso_lie_rTensor_tangentPoint (I := I) X₀.X L hcomm (𝟙 X₀.X) LinearMap.id
      (fun v => by rw [LinearMap.id_apply, Over.id_left, Category.comp_id]) hU ε hunit'
      coordinates
  refine ⟨c.toLinearEquiv.symm, fun v i x => ?_⟩
  have htop := top_le_tangentPoint_preimage X₀.X L hcomm hU ε hunit' v
  exact ⟨htop, (hc v i (c.toLinearEquiv.symm (v ⊗ₜ i))).1
    (c.toLinearEquiv.apply_symm_apply (v ⊗ₜ i)) htop x⟩

/-- The group object rebuilt from the relative group law of a group object over a field has the
same multiplication. -/
private theorem groupLaw_grpObjOverMk_mul {k : Type u} [Field k]
    (Y : Over (Spec (CommRingCat.of k))) [GrpObj Y] :
    (AbelianDeformGeneratorUnit7Tangent.groupLaw Y).grpObjOverMk.mul = (μ[Y] : Y ⊗ Y ⟶ Y) := by
  apply (GoodReductionJacobian.overHomEquivSchemeHomOver (Y ⊗ Y) Y.hom).injective
  refine (GoodReductionJacobian.RelativeGroupLaw.grpObjOverMk_mul_eq
    (AbelianDeformGeneratorUnit7Tangent.groupLaw Y)).trans ?_
  rw [MonObj.mul_eq_mul]
  rfl

/-- The group object rebuilt from the relative group law of a group object over a field is the
given group object. -/
private theorem groupLaw_grpObjOverMk_eq {k : Type u} [Field k]
    (Y : Over (Spec (CommRingCat.of k))) [GrpObj Y] :
    ((AbelianDeformGeneratorUnit7Tangent.groupLaw Y).grpObjOverMk : GrpObj Y) = ‹GrpObj Y› :=
  GrpObj.ext _ _ (MonObj.ext _ _ (groupLaw_grpObjOverMk_mul Y))

/-- Coefficient forms of a differential agree for two equal group structures on one object. -/
private theorem isCoefficientDifferential_iff_of_grp_eq {k I : Type u} [Field k]
    [AddCommGroup I] [Module k I] (Y : Over (Spec (CommRingCat.of k)))
    (g₁ g₂ : GrpObj Y) (c₁ : letI := g₁; IsCommMonObj Y) (c₂ : letI := g₂; IsCommMonObj Y)
    (hg : g₁ = g₂) (m₀ : Y ⟶ Y) {U : Y.left.Opens} (hU : IsAffineOpen U)
    (ε : letI := sectionAlg Y.hom U; Γ(Y.left, U) →ₐ[k] k)
    (hunit₁ : letI := sectionAlg Y.hom U
      ∀ (A : Type u) [CommRing A] [Algebra k A],
        letI := AbelianDeformUnpolarized.AbelianDeformAffineCoordinatesProofs.commGroupOfPoints
          (AbelianDeformUnpolarized.AbelianDeformAffineCoordinatesProofs.affineOver k A)
          (@CommGrp.mk _ _ _ _ Y g₁ c₁)
        AbelianDeformUnpolarized.AbelianDeformAffineCoordinatesProofs.affineOverMap
            ((Algebra.ofId k A).comp ε) ≫
          AbelianDeformUnpolarized.AbelianDeformAffineCoordinatesProofs.affineOpenOver Y hU = 1)
    (hunit₂ : letI := sectionAlg Y.hom U
      ∀ (A : Type u) [CommRing A] [Algebra k A],
        letI := AbelianDeformUnpolarized.AbelianDeformAffineCoordinatesProofs.commGroupOfPoints
          (AbelianDeformUnpolarized.AbelianDeformAffineCoordinatesProofs.affineOver k A)
          (@CommGrp.mk _ _ _ _ Y g₂ c₂)
        AbelianDeformUnpolarized.AbelianDeformAffineCoordinatesProofs.affineOverMap
            ((Algebra.ofId k A).comp ε) ≫
          AbelianDeformUnpolarized.AbelianDeformAffineCoordinatesProofs.affineOpenOver Y hU = 1)
    (coordinates : letI := sectionAlg Y.hom U
      AugmentationDerivationCoordinates (I := I) ε)
    (τ : letI := sectionAlg Y.hom U
      coordinates.coefficients ⟶ coordinates.coefficients) :
    letI := sectionAlg Y.hom U
    IsCoefficientDifferential (@CommGrp.mk _ _ _ _ Y g₁ c₁) m₀ hU ε hunit₁ coordinates τ ↔
      IsCoefficientDifferential (@CommGrp.mk _ _ _ _ Y g₂ c₂) m₀ hU ε hunit₂ coordinates τ := by
  subst hg
  exact Iff.rfl

private theorem compositePullback_chartTensor
    {k A L B T I : Type u} [Field k] [CommRing A] [CommRing L] [CommRing B] [CommRing T]
    [Algebra k A] [Algebra k L] [Algebra k B] [Algebra k T]
    [Algebra T A] [Algebra T L] [IsScalarTower k T A] [IsScalarTower k T L]
    [AddCommGroup I] [Module k I]
    (G : CommGrp (Over (Spec (CommRingCat.of k))))
    (j : affineOver k B ⟶ G.X) [IsOpenImmersion j.left] (ε : B →ₐ[k] k)
    (hj : ∀ (R : Type u) [CommRing R] [Algebra k R],
      letI := commGroupOfPoints (affineOver k R) G
      affineOverMap ((Algebra.ofId k R).comp ε) ≫ j = 1)
    (coordinates : AugmentationDerivationCoordinates (I := I) ε)
    (tgt : affineOver k T ⟶ G.X) (f : L →ₐ[k] A)
    (v : Derivation k T (L ⊗[k] I)) (w : Derivation k T (A ⊗[k] I))
    (hbase : ∀ a, f (algebraMap T L a) = algebraMap T A a)
    (hderiv : ∀ a, TensorProduct.map f.toLinearMap (LinearMap.id : I →ₗ[k] I) (v a) = w a)
    (x : L ⊗[k] coordinates.coefficients) (y : A ⊗[k] coordinates.coefficients)
    (hx : coordinates.equiv L x =
      translatedAffineChartCoordinates (A := L) (C := T) (M := L ⊗[k] I) G j ε (hj L) tgt v)
    (hy : coordinates.equiv A y =
      translatedAffineChartCoordinates (A := A) (C := T) (M := A ⊗[k] I) G j ε (hj A) tgt w) :
    y = TensorProduct.map f.toLinearMap LinearMap.id x := by
  let l := TensorProduct.map f.toLinearMap (LinearMap.id : I →ₗ[k] I)
  have hl (a : L) (z : L ⊗[k] I) : l (a • z) = f a • l z := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [smul_zero, map_zero]
    | tmul b i =>
      simp only [l, TensorProduct.smul_tmul', TensorProduct.map_tmul, smul_eq_mul,
        AlgHom.toLinearMap_apply, map_mul, LinearMap.id_apply]
    | add z z' hz hz' => rw [smul_add, map_add, map_add, hz, hz', smul_add]
  have heval (z : L ⊗[k] coordinates.coefficients) (b : B) :
      coordinates.equiv A (TensorProduct.map f.toLinearMap LinearMap.id z) b =
        l (coordinates.equiv L z b) := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero, zero_apply]
    | tmul a c =>
      simp only [l, TensorProduct.map_tmul, coordinates.equiv_tmul, LinearMap.id_apply,
        AlgHom.toLinearMap_apply]
    | add z z' hz hz' =>
      simp only [map_add, add_apply, hz, hz']
  apply (coordinates.equiv A).injective
  refine DFunLike.ext _ _ fun b => ?_
  rw [heval, hx, hy]
  exact (translatedAffineChartCoordinates_natural G j ε (hj L) (hj A) tgt v w
    f l hl hbase hderiv b).symm

private theorem compositePrecompose_coefficientDifferential
    {k I : Type u} [Field k] [AddCommGroup I] [Module k I]
    (X₀ : CommGrp (Over (Spec (CommRingCat.of k)))) (m₀ : X₀.X ⟶ X₀.X) [IsMonHom m₀]
    {U : X₀.X.left.Opens} (hU : IsAffineOpen U)
    (ε : letI := sectionAlg X₀.X.hom U; Γ(X₀.X.left, U) →ₐ[k] k)
    (hunit : letI := sectionAlg X₀.X.hom U
      ∀ (R : Type u) [CommRing R] [Algebra k R],
        letI := commGroupOfPoints (affineOver k R) X₀
        affineOverMap ((Algebra.ofId k R).comp ε) ≫ affineOpenOver X₀.X hU = 1)
    (coordinates : letI := sectionAlg X₀.X.hom U
      AugmentationDerivationCoordinates (I := I) ε)
    (eL : letI := sectionAlg X₀.X.hom U
      (Lie X₀.X (AbelianDeformGeneratorUnit7Tangent.groupLaw X₀.X) ⊗[k] I) ≃ₗ[k]
        coordinates.coefficients)
    (heL : letI := sectionAlg X₀.X.hom U
      let L := AbelianDeformGeneratorUnit7Tangent.groupLaw X₀.X
      ∀ (v : Lie X₀.X L) (i : I) (a : Γ(X₀.X.left, U)),
        ∃ ha : ⊤ ≤ (tangentPoint X₀.X L v).1 ⁻¹ᵁ U,
          coordinates.evaluate a (eL (v ⊗ₜ i)) =
            ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber k))).hom.hom
              (((tangentPoint X₀.X L v).1.appLE U ⊤ ha).hom a)).snd • i) :
    letI := sectionAlg X₀.X.hom U
    IsCoefficientDifferential X₀ m₀ hU ε hunit coordinates
      (ModuleCat.ofHom (eL.toLinearMap ∘ₗ
        (AbelianDeformGeneratorUnit7Tangent.tangentDifferential m₀ (MonObj.one_comp m₀)).rTensor I
          ∘ₗ eL.symm.toLinearMap)) := by
  letI := sectionAlg X₀.X.hom U
  let D := ModuleCat.ofHom (eL.toLinearMap ∘ₗ
    (AbelianDeformGeneratorUnit7Tangent.tangentDifferential m₀ (MonObj.one_comp m₀)).rTensor I
      ∘ₗ eL.symm.toLinearMap)
  let L := AbelianDeformGeneratorUnit7Tangent.groupLaw X₀.X
  have hcomm : letI := L.grpObjOverMk; IsCommMonObj (Over.mk X₀.X.hom) :=
    L.isCommMonObj_grpObjOverMk_iff_mul_comm.mpr fun t x y =>
      @GoodReductionJacobian.relativeGroupLawOfGrpObj_mul_comm_of_isCommMonObj k _ _ X₀.X.hom
        X₀.grp X₀.comm _ t x y
  have hη := groupLaw_grpObjOverMk_one X₀.X
  have hunit' : ∀ (A : Type u) [CommRing A] [Algebra k A],
      letI := AbelianDeformUnpolarized.AbelianDeformAffineCoordinatesProofs.commGroupOfPoints
        (AbelianDeformUnpolarized.AbelianDeformAffineCoordinatesProofs.affineOver k A)
        (fibreGroup[X₀.X, L, hcomm])
      AbelianDeformUnpolarized.AbelianDeformAffineCoordinatesProofs.affineOverMap
          ((Algebra.ofId k A).comp ε) ≫
        AbelianDeformUnpolarized.AbelianDeformAffineCoordinatesProofs.affineOpenOver
          (fibreGroup[X₀.X, L, hcomm]).X hU = 1 := by
    intro A _ _
    have h := hunit A
    change _ = CartesianMonoidalCategory.toUnit _ ≫ L.grpObjOverMk.one
    rw [hη]
    exact h
  obtain ⟨τ₀, hτ₀⟩ := exists_isCoefficientDifferential_of_isMonHom X₀ m₀ hU ε hunit coordinates
  have hτ₀' := (isCoefficientDifferential_iff_of_grp_eq X₀.X L.grpObjOverMk X₀.grp hcomm X₀.comm
    (groupLaw_grpObjOverMk_eq X₀.X) m₀ hU ε hunit' hunit coordinates τ₀).mpr hτ₀
  obtain ⟨c, hc, hcev⟩ :=
    exists_coefficients_iso_lie_rTensor_tangentPoint (I := I) X₀.X L hcomm m₀
      (AbelianDeformGeneratorUnit7Tangent.tangentDifferential m₀ (MonObj.one_comp m₀))
      (AbelianDeformGeneratorUnit7Tangent.tangentPoint_tangentDifferential m₀
        (MonObj.one_comp m₀)) hU ε hunit' coordinates
  have hcτ := hc τ₀ hτ₀'
  have hceL : ∀ z, c.hom.hom (eL z) = z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul v i =>
      refine (hcev v i (eL (v ⊗ₜ i))).2 fun _ b => ?_
      obtain ⟨_, h⟩ := heL v i b
      exact h
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  have hc' : ∀ w, c.hom.hom w = eL.symm w := fun w => by
    conv_lhs => rw [← eL.apply_symm_apply w]
    exact hceL _
  have hτD : τ₀ = D := by
    ext w
    have h1 := congrArg (fun f => f.hom w) hcτ
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom, hc'] at h1
    have h2 := congrArg eL h1
    rw [LinearEquiv.apply_symm_apply] at h2
    exact h2
  change IsCoefficientDifferential X₀ m₀ hU ε hunit coordinates D
  rw [← hτD]
  exact hτ₀

private theorem compositePrecompose_chartTensor
    {k I A L T : Type u} [Field k] [AddCommGroup I] [Module k I]
    [CommRing A] [CommRing L] [CommRing T] [Algebra k A] [Algebra k L] [Algebra k T]
    [Algebra L A] [Algebra T A] [IsScalarTower k L A] [IsScalarTower k T A]
    (X₀ : CommGrp (Over (Spec (CommRingCat.of k)))) (m₀ : X₀.X ⟶ X₀.X) [IsMonHom m₀]
    {U : X₀.X.left.Opens} (hU : IsAffineOpen U)
    (ε : letI := sectionAlg X₀.X.hom U; Γ(X₀.X.left, U) →ₐ[k] k)
    (hunit : letI := sectionAlg X₀.X.hom U
      ∀ (R : Type u) [CommRing R] [Algebra k R],
        letI := commGroupOfPoints (affineOver k R) X₀
        affineOverMap ((Algebra.ofId k R).comp ε) ≫ affineOpenOver X₀.X hU = 1)
    (coordinates : letI := sectionAlg X₀.X.hom U
      AugmentationDerivationCoordinates (I := I) ε)
    (D : letI := sectionAlg X₀.X.hom U; coordinates.coefficients ⟶ coordinates.coefficients)
    (hD : IsCoefficientDifferential X₀ m₀ hU ε hunit coordinates D)
    (src : affineOver k L ⟶ X₀.X) (tgt : affineOver k T ⟶ X₀.X) (g : T →ₐ[k] L)
    (v : Derivation k L (A ⊗[k] I)) (w : Derivation k T (A ⊗[k] I))
    (hcharts : src ≫ m₀ = affineOverMap g ≫ tgt)
    (hbase : ∀ a, algebraMap L A (g a) = algebraMap T A a)
    (hderiv : ∀ a, v (g a) = w a) :
    letI := sectionAlg X₀.X.hom U
    ∀ (x y : A ⊗[k] coordinates.coefficients),
      coordinates.equiv A x =
        translatedAffineChartCoordinates (A := A) (C := L) (M := A ⊗[k] I)
          X₀ (affineOpenOver X₀.X hU) ε (hunit A) src v →
      coordinates.equiv A y =
        translatedAffineChartCoordinates (A := A) (C := T) (M := A ⊗[k] I)
          X₀ (affineOpenOver X₀.X hU) ε (hunit A) tgt w →
      y = LinearMap.lTensor A D.hom x := by
  letI := sectionAlg X₀.X.hom U
  intro x y hx hy
  let B := Γ(X₀.X.left, U)
  let j := affineOpenOver X₀.X hU
  let aBase : B →ₐ[k] A := (Algebra.ofId k A).comp ε
  letI : Algebra B A := aBase.toRingHom.toAlgebra
  letI : IsScalarTower k B A := IsScalarTower.of_algHom aBase
  obtain ⟨dh, hdh⟩ :=
    exists_translatedAffineChartCoordinates_monHom (M := A ⊗[k] I) X₀ m₀ j ε (hunit A)
  have hid : affineOverMap (AlgHom.id k B) = 𝟙 _ := by
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom (RingHom.id B)) = 𝟙 _
    rw [CommRingCat.ofHom_id, Spec.map_id]
  have hd (z : A ⊗[k] coordinates.coefficients) :
      dh (coordinates.equiv A z) = coordinates.equiv A (LinearMap.lTensor A D.hom z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add z z' hz hz' => simp only [map_add, hz, hz']
    | tmul a c =>
      obtain ⟨d, hd⟩ := (translatedAffineChartCoordinates_bijective
        (A := B) (M := B ⊗[k] I) X₀ j ε (hunit B) j).2 (coordinates.equiv B (1 ⊗ₜ c))
      have hm := hD.chart (C := B) (E := B) j (j ≫ m₀) d d
        (by change j ≫ m₀ = affineOverMap (AlgHom.id k B) ≫ (j ≫ m₀)
            rw [hid, Category.id_comp]) (fun _ => rfl) (1 ⊗ₜ c) hd.symm
      rw [LinearMap.lTensor_tmul] at hm
      let l : B ⊗[k] I →ₗ[k] A ⊗[k] I :=
        a • TensorProduct.map aBase.toLinearMap (LinearMap.id : I →ₗ[k] I)
      have hl (b : B) (z : B ⊗[k] I) : l (b • z) = aBase b • l z := by
        induction z using TensorProduct.induction_on with
        | zero => simp only [smul_zero, map_zero]
        | tmul b' i =>
          simp only [l, LinearMap.smul_apply, TensorProduct.smul_tmul',
            TensorProduct.map_tmul, AlgHom.toLinearMap_apply, smul_eq_mul, map_mul,
            LinearMap.id_apply, mul_left_comm a (aBase b)]
        | add z z' hz hz' => rw [smul_add, map_add, map_add, hz, hz', smul_add]
      let lB : B ⊗[k] I →ₗ[B] A ⊗[k] I :=
        { toFun := l
          map_add' := map_add l
          map_smul' := fun b z => (hl b z).trans (algebraMap_smul A b (l z)) }
      let dA : Derivation k B (A ⊗[k] I) := lB.compDer d
      have hnat (q : affineOver k B ⟶ X₀.X) (t : coordinates.coefficients)
          (hq : translatedAffineChartCoordinates X₀ j ε (hunit B) q d =
            coordinates.equiv B (1 ⊗ₜ t)) :
          translatedAffineChartCoordinates X₀ j ε (hunit A) q dA =
            coordinates.equiv A (a ⊗ₜ t) := by
        refine DFunLike.ext _ _ fun b => ?_
        rw [← translatedAffineChartCoordinates_natural X₀ j ε (hunit B) (hunit A)
          q d dA aBase l hl (fun _ => rfl) (fun _ => rfl), hq]
        simp only [l, coordinates.equiv_tmul, LinearMap.smul_apply, TensorProduct.map_tmul,
          AlgHom.toLinearMap_apply, map_one, LinearMap.id_apply, TensorProduct.smul_tmul',
          smul_eq_mul, mul_one]
      have hc := hdh j (j ≫ m₀) (AlgHom.id k B) dA dA
        (by rw [hid, Category.id_comp]) (fun _ => rfl) (fun _ => rfl)
      rw [hnat j c hd, hnat (j ≫ m₀) (D.hom c) hm] at hc
      rw [LinearMap.lTensor_tmul]
      exact hc.symm
  apply (coordinates.equiv A).injective
  rw [hy, hdh src tgt g v w hcharts hbase hderiv, ← hx, hd]

theorem closedFibreCech_endomorphism_faces_aux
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
      T.target ≫ eD.hom = eC.hom ≫ E.map pullback.cochain := by
  let _ := sectionAlg X₀.X.hom U
  intro E D τD eC eD
  have hD : IsCoefficientDifferential X₀ m₀ hU ε hunit coordinates D :=
    compositePrecompose_coefficientDifferential X₀ m₀ hU ε hunit coordinates eL heL
  exact closedFibreCech_generator_faces ρ I hI X₀ p φ hφ m hm m₀ hm₀ F hAffine T refinement
    pullback hrefinement hpullback hU ε hunit coordinates e he e' he' D hD

section PureCochainComparison

local instance {S : Type u} [CommRing S] : HasProducts.{u} (ModuleCat.{u} S) :=
  fun D => ModuleCat.hasLimitsOfShape (J := Discrete D) (R := S)

private theorem coefficientCech_cochain_eq_tmul
    {k S : Type u} [Field k] [CommRing S] (ρ : S →+* k) (T : ModuleCat.{u} k)
    {V : Scheme.{u}} {Ix : Type u} [Finite Ix] (U : Ix → V.Opens)
    (Q : V.Opensᵒᵖ ⥤ ModuleCat.{u} k) (n : ℕ) :
    let G := coefficientFunctor ρ T
    let C := (cechComplexFunctor U).obj Q
    let E := (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj C
    ∀ (y : E.X n) (x : C.X n) (t : T),
      (∀ s : Fin (n + 1) → Ix,
        (G.map (cechπ U Q n s)).hom y = (cechπ U Q n s).hom x ⊗ₜ[k] t) →
      y = (show (E.X n : Type u) from x ⊗ₜ[k] t) := by
  intro G C E y x t h
  let β := AbelianDeformUnpolarized.AbelianDeformTangentCoordinates.cechMapIso G U Q
  have inj : Function.Injective (β.hom.f n).hom :=
    (ModuleCat.mono_iff_injective (β.hom.f n)).mp
      (show Mono (HomologicalComplex.Hom.isoApp β n).hom from inferInstance)
  apply inj
  apply (cochain_projections_bijective U (Q ⋙ G) n).1
  funext s
  have hβ :=
    AbelianDeformUnpolarized.AbelianDeformTangentCoordinatesIsoChecks.cechMapIso_hom_f_comp_π G U Q n s
  exact (ConcreteCategory.congr_hom hβ y).trans
    ((h s).trans (ConcreteCategory.congr_hom hβ (x ⊗ₜ[k] t)).symm)

private theorem morphismCechIso_cochain_eq_tmul
    {k S : Type u} [Field k] [CommRing S] (ρ : S →+* k) (T : ModuleCat.{u} k)
    (X₀ : Over (Spec (CommRingCat.of k))) [X₀.left.IsSeparated] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of S)) (I : Type u) [AddCommGroup I] [Module S I]
    (φ : X₀.left ⟶ X) (hAffine : ∀ U : X.Opens, IsAffineOpen U → IsAffineOpen (φ ⁻¹ᵁ U))
    (m : X ⟶ X) {K : X.OrderedAffineCover} (F : MorphismCover m K K)
    (e : AlongCoordinateFamily ρ T X₀ p I φ m) (he : e.Natural) :
    let A := AbelianDeformUnpolarized.AbelianDeformClosedFibreProofs.preimageOrderedAffineCover
      φ hAffine F.cover
    let C := structureCech X₀ A
    let M := morphismCech (p := p) (q := p) m I F
    let Q := AbelianDeformCohomology.structureSections X₀
    let G := coefficientFunctor ρ T
    let E := (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj C
    ∀ (c : C.X 1) (d : M.X 1) (t : T)
      (hs : ∀ s : Fin 2 → F.cover.ι, IsAffineOpen (φ ⁻¹ᵁ (inter F.opens s).1)),
      (∀ s : Fin 2 → F.cover.ι,
        ∃ ha : φ ⁻¹ᵁ (inter F.opens s).1 ≤ inter A.U s,
          let a := (cechπ A.U Q 1 s).hom c
          let D := (cechπ F.opens (derivationsAlongPresheaf (p := p) (q := p) m I) 1 s).hom d
          (e _ (inter_opens_le_preimage F s) (hs s)).hom.hom D =
            (show ((G.obj (Q.obj (Opposite.op (φ ⁻¹ᵁ (inter F.opens s).1)))) : Type u) from
              sectionRes X₀.hom ha a ⊗ₜ[k] t)) →
      ((morphismCechIso ρ T X₀ p I φ hAffine m F e he).hom.f 1).hom d =
        (show (E.X 1 : Type u) from c ⊗ₜ[k] t) := by
  intro A C M Q G E c d t hs hchart
  let α : M ≅ E := morphismCechIso ρ T X₀ p I φ hAffine m F e he
  apply coefficientCech_cochain_eq_tmul ρ T A.U Q 1 ((α.hom.f 1).hom d) c t
  intro s
  obtain ⟨ha, hcoord⟩ := hchart s
  let g := (eqToHom (preimage_inter_opens_fst φ F s).symm).op
  let a := (cechπ A.U Q 1 s).hom c
  let D := (cechπ F.opens (derivationsAlongPresheaf (p := p) (q := p) m I) 1 s).hom d
  have hα := morphismCechIso_hom_f_comp_π ρ T X₀ p I φ hAffine m F e he 1 s (hs s)
  refine (ConcreteCategory.congr_hom hα d).trans ?_
  change (G.map (Q.map g)).hom ((e _ (inter_opens_le_preimage F s) (hs s)).hom.hom D) = _
  change (e _ (inter_opens_le_preimage F s) (hs s)).hom.hom D = _ at hcoord
  rw [hcoord]
  change (Q.map g).hom (sectionRes X₀.hom ha a) ⊗ₜ[k] t = a ⊗ₜ[k] t
  have hid : (homOfLE ha).op ≫ g = 𝟙 _ := Subsingleton.elim _ _
  have hres : (Q.map g).hom (sectionRes X₀.hom ha a) = a := by
    have hmap : Q.map (homOfLE ha).op ≫ Q.map g = 𝟙 _ :=
      (Q.map_comp (homOfLE ha).op g).symm.trans
        ((congrArg (fun f => Q.map f) hid).trans (Q.map_id _))
    exact ConcreteCategory.congr_hom hmap a
  let _ := sectionAlg X₀.hom (inter A.U s)
  exact congrArg (fun b : Γ(X₀.left, inter A.U s) => b ⊗ₜ[k] t) hres

private theorem homology_coordinates_eq_of_pure_cycles
    {k S L I : Type u} [Field k] [CommRing S] [AddCommGroup L] [Module k L]
    [AddCommGroup I] [Module k I] (ρ : S →+* k) (T : ModuleCat.{u} k)
    (C : CochainComplex (ModuleCat.{u} k) ℕ) (M : CochainComplex (ModuleCat.{u} S) ℕ)
    (eL : (L ⊗[k] I) ≃ₗ[k] T) (b : M.homology 1 ≃+ ((C.homology 1 ⊗[k] L) ⊗[k] I)) :
    let E := ((coefficientFunctor ρ T).mapHomologicalComplex (ComplexShape.up ℕ)).obj C
    ∀ (α : M ⟶ E) (eH : E.homology 1 ≃+ (C.homology 1 ⊗[k] T)),
      (∀ (w : E.cycles 1) (z : C.cycles 1) (t : T),
        (E.iCycles 1).hom w = (show (E.X 1 : Type u) from (C.iCycles 1).hom z ⊗ₜ[k] t) →
        eH ((E.homologyπ 1).hom w) = (C.homologyπ 1).hom z ⊗ₜ[k] t) →
      (∀ (w : C.cycles 1) (v : L) (i : I),
        ∃ z : M.cycles 1,
          b ((M.homologyπ 1).hom z) = (((C.homologyπ 1).hom w) ⊗ₜ[k] v) ⊗ₜ[k] i ∧
          (α.f 1).hom ((M.iCycles 1).hom z) =
            (show (E.X 1 : Type u) from (C.iCycles 1).hom w ⊗ₜ[k] eL (v ⊗ₜ[k] i))) →
      ∀ x : M.homology 1,
        (TensorProduct.assoc k (C.homology 1) L I).symm
          (eL.symm.toLinearMap.lTensor (C.homology 1) (eH ((HomologicalComplex.homologyMap α 1).hom x))) =
          b x := by
  intro E α eH heH hp x
  let result : M.homology 1 →+ ((C.homology 1 ⊗[k] L) ⊗[k] I) :=
    (TensorProduct.assoc k _ _ _).symm.toLinearMap.toAddMonoidHom.comp
      ((eL.symm.toLinearMap.lTensor _).toAddMonoidHom.comp
        (eH.toAddMonoidHom.comp (HomologicalComplex.homologyMap α 1).hom.toAddMonoidHom))
  let f := result.comp b.symm.toAddMonoidHom
  have pure (a : C.homology 1) (v : L) (i : I) :
      f ((a ⊗ₜ[k] v) ⊗ₜ[k] i) = (a ⊗ₜ[k] v) ⊗ₜ[k] i := by
    obtain ⟨w, rfl⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ 1)).mp inferInstance a
    obtain ⟨z, hz, hz'⟩ := hp w v i
    change result (b.symm _) = _
    have hb := congrArg b.symm hz
    rw [AddEquiv.symm_apply_apply] at hb
    rw [← hb]
    let zz := (HomologicalComplex.cyclesMap α 1).hom z
    have hzcycle : (E.iCycles 1).hom zz = (α.f 1).hom ((M.iCycles 1).hom z) :=
      ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i α 1) z
    have hzmap : (HomologicalComplex.homologyMap α 1).hom ((M.homologyπ 1).hom z) =
        (E.homologyπ 1).hom zz :=
      ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality α 1) z
    change (TensorProduct.assoc k _ _ _).symm (eL.symm.toLinearMap.lTensor _
      (eH ((HomologicalComplex.homologyMap α 1).hom ((M.homologyπ 1).hom z)))) = _
    rw [hzmap, heH zz w (eL (v ⊗ₜ[k] i)) (hzcycle.trans hz'), LinearMap.lTensor_tmul,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, TensorProduct.assoc_symm_tmul]
  have hf (s : (C.homology 1 ⊗[k] L) ⊗[k] I) : f s = s := by
    induction s using TensorProduct.induction_on with
    | zero => exact map_zero f
    | add a b ha hb => rw [map_add, ha, hb]
    | tmul a i =>
      induction a using TensorProduct.induction_on with
      | zero => rw [TensorProduct.zero_tmul, map_zero]
      | add a b ha hb => rw [TensorProduct.add_tmul, map_add, ha, hb]
      | tmul a v => exact pure a v i
  have hx := hf (b x)
  change result (b.symm (b x)) = _ at hx
  rwa [AddEquiv.symm_apply_apply] at hx

private theorem morphismCechIso_homology_eq_of_tuple_coords
    {k S L : Type u} [Field k] [CommRing S] [AddCommGroup L] [Module k L]
    (ρ : S →+* k) (T : ModuleCat.{u} k)
    (X₀ : Over (Spec (CommRingCat.of k))) [X₀.left.IsSeparated] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of S)) (I : Type u) [AddCommGroup I] [Module S I] [Module k I]
    (φ : X₀.left ⟶ X) (hAffine : ∀ U : X.Opens, IsAffineOpen U → IsAffineOpen (φ ⁻¹ᵁ U))
    (m : X ⟶ X) {K : X.OrderedAffineCover} (F : MorphismCover m K K)
    (e : AlongCoordinateFamily ρ T X₀ p I φ m) (he : e.Natural)
    (eL : (L ⊗[k] I) ≃ₗ[k] T) :
    let A := AbelianDeformUnpolarized.AbelianDeformClosedFibreProofs.preimageOrderedAffineCover
      φ hAffine F.cover
    let C := structureCech X₀ A
    let M := morphismCech (p := p) (q := p) m I F
    let Q := AbelianDeformCohomology.structureSections X₀
    let E := ((coefficientFunctor ρ T).mapHomologicalComplex (ComplexShape.up ℕ)).obj C
    ∀ (b : M.homology 1 ≃+ ((C.homology 1 ⊗[k] L) ⊗[k] I))
      (eH : E.homology 1 ≃+ (C.homology 1 ⊗[k] T))
      (_ : ∀ (w : E.cycles 1) (z : C.cycles 1) (t : T),
        (E.iCycles 1).hom w = (show (E.X 1 : Type u) from (C.iCycles 1).hom z ⊗ₜ[k] t) →
        eH ((E.homologyπ 1).hom w) = (C.homologyπ 1).hom z ⊗ₜ[k] t)
      (hs : ∀ s : Fin 2 → F.cover.ι, IsAffineOpen (φ ⁻¹ᵁ (inter F.opens s).1)),
      (∀ (w : C.cycles 1) (v : L) (i : I), ∃ z : M.cycles 1,
        b ((M.homologyπ 1).hom z) = (((C.homologyπ 1).hom w) ⊗ₜ[k] v) ⊗ₜ[k] i ∧
        ∀ s : Fin 2 → F.cover.ι, ∃ ha : φ ⁻¹ᵁ (inter F.opens s).1 ≤ inter A.U s,
          (e _ (inter_opens_le_preimage F s) (hs s)).hom.hom
              ((cechπ F.opens (derivationsAlongPresheaf (p := p) (q := p) m I) 1 s).hom
                ((M.iCycles 1).hom z)) =
            (show ((coefficientFunctor ρ T).obj (Q.obj (Opposite.op (φ ⁻¹ᵁ (inter F.opens s).1)))
                : Type u) from
              sectionRes X₀.hom ha ((cechπ A.U Q 1 s).hom ((C.iCycles 1).hom w)) ⊗ₜ[k]
                eL (v ⊗ₜ[k] i))) →
      ∀ x : M.homology 1,
        (TensorProduct.assoc k (C.homology 1) L I).symm
          (eL.symm.toLinearMap.lTensor (C.homology 1)
            (eH ((HomologicalComplex.homologyMap
              (morphismCechIso ρ T X₀ p I φ hAffine m F e he).hom 1).hom x))) = b x := by
  intro A C M Q E b eH heH hs hp x
  refine homology_coordinates_eq_of_pure_cycles ρ T C M eL b
    (morphismCechIso ρ T X₀ p I φ hAffine m F e he).hom eH heH ?_ x
  intro w v i
  obtain ⟨z, hz, hchart⟩ := hp w v i
  exact ⟨z, hz, morphismCechIso_cochain_eq_tmul ρ T X₀ p I φ hAffine m F e he
    ((C.iCycles 1).hom w) ((M.iCycles 1).hom z) (eL (v ⊗ₜ[k] i)) hs hchart⟩

private theorem coefficient_tmul_of_restrict_id
    {k S : Type u} [Field k] [CommRing S] (ρ : S →+* k) (T : ModuleCat.{u} k)
    (X₀ : Over (Spec (CommRingCat.of k))) {V : X₀.left.Opens} (h : V ≤ V)
    (d : (coefficientFunctor ρ T).obj
      ((AbelianDeformCohomology.structureSections X₀).obj (Opposite.op V)))
    (a : Γ(X₀.left, V)) (t : T) :
    letI := sectionAlg X₀.hom V
    ((coefficientFunctor ρ T).map
        ((AbelianDeformCohomology.structureSections X₀).map (homOfLE h).op)).hom d =
      (show (Γ(X₀.left, V) ⊗[k] T : Type u) from a ⊗ₜ[k] t) →
    d = (show ((coefficientFunctor ρ T).obj
        ((AbelianDeformCohomology.structureSections X₀).obj (Opposite.op V)) : Type u) from
      a ⊗ₜ[k] t) := by
  intro hc
  have hr : (AbelianDeformCohomology.structureSections X₀).map (homOfLE h).op = 𝟙 _ := by
    change (AbelianDeformCohomology.structureSections X₀).map (𝟙 _) = 𝟙 _
    exact CategoryTheory.Functor.map_id _ _
  rw [hr, CategoryTheory.Functor.map_id] at hc
  exact hc

end PureCochainComparison

set_option maxHeartbeats 400000 in
theorem invariantDefectCoordinates_refine_eq_aux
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
                he'.natural).hom 1).hom x)))) := by
  let _ : GrpObj (BC[ρ].obj X) := Functor.grpObjObj (F := BC[ρ]) (G := X)
  let _ : IsCommMonObj (BC[ρ].obj X) := Functor.isCommMonObj_obj (F := BC[ρ]) (M := X)
  intro X₀ φ p I ρ' _ hAffine U hU ε hunit coordinates eL heL eH heH j _ F e' he' K₀ J₀ Q₁ Q₂ x
  let _ := sectionAlg X₀.X.hom U
  let _ : IsAffine (terminal (Scheme.{u})) :=
    IsAffine.of_isIso (specULiftZIsTerminal.uniqueUpToIso terminalIsTerminal).inv
  let _ : X.left.IsSeparated := ⟨by rw [← terminal.comp_from X.hom]; infer_instance⟩
  have hsrc : ∀ s : Fin 2 → F.cover.ι, IsAffineOpen (inter F.opens s).1 := fun s => by
    rw [Stacks.CategoryTheory.CechComplex.inter_eq_iInf, Prod.fst_iInf]
    exact IsAffineOpen.iInf fun r => F.cover.isAffineOpen (s r)
  have hs : ∀ s : Fin 2 → F.cover.ι, IsAffineOpen (φ ⁻¹ᵁ (inter F.opens s).1) :=
    fun s => hAffine _ (hsrc s)
  refine (coord.refine_coherent j F Q₂ x).symm.trans ((coord.refine_coherent j F Q₁ x).trans ?_)
  refine congrArg _ ?_
  refine (morphismCechIso_homology_eq_of_tuple_coords (ρ' : R' →+* k) coordinates.coefficients
    X₀.X p I φ hAffine j.left F e' he'.natural eL (coord.equiv j F _) (eH _) (heH _) hs ?_ x).symm
  intro w v i
  let _ : IsAffineHom φ := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @IsAffineHom) (IsPullback.of_hasPullback X.hom σ[(ρ : R →+* k)]).flip
    (isAffineHom_of_isAffine σ[(ρ : R →+* k)])
  obtain ⟨z, hz, hchart⟩ := coord.pure_cycle j F
    (show (structureCech X₀.X (F.cover.affinePullback φ)).cycles 1 from w) v i
  refine ⟨z, hz, fun s => ?_⟩
  let W := inter F.opens s
  let hW := inter_opens_le_preimage F s
  let P : AffinePair j.left W := {
    source := W.1
    target := W.2
    le_source := le_rfl
    le_target := le_rfl
    affine_source := hsrc s
    affine_target := by
      change IsAffineOpen (inter F.opens s).2
      rw [Stacks.CategoryTheory.CechComplex.inter_eq_iInf, Prod.snd_iInf]
      exact IsAffineOpen.iInf fun r => K.isAffineOpen (F.target (s r))
    le_preimage := hW }
  obtain ⟨ha, hp⟩ := hchart s P
  refine ⟨ha, ?_⟩
  exact coefficient_tmul_of_restrict_id (ρ' : R' →+* k) coordinates.coefficients X₀.X
    (φ.preimage_mono P.le_source) _ _ _
    ((AbelianDeformGeneratorUnit7PureProofs.alongCoordinates_restrict_eq_iff_pure
      π ρ hπ hsmall X hU ε hunit coordinates eL heL j e' he' W hW (hs s) P _ _ v i).2 hp)

-- Private steps for the two degree-one composite summands.
open Stacks.CategoryTheory.CechComplex (inter_eq_iInf)

private theorem compositeTupleOpen_components
    {X : Scheme.{u}} {m : X ⟶ X} {K : X.OrderedAffineCover}
    (F : MorphismCover m K K) (H : MorphismCover m F.cover F.cover)
    {n : ℕ} (s : Fin n → H.cover.ι) :
    (inter (compositeMorphismCover F F H).opens s).1 = inter H.cover.U s ∧
      (inter H.opens s).2 = inter F.cover.U (H.target ∘ s) ∧
      (inter (compositeMorphismCover F F H).opens s).2 =
        inter K.U (F.target ∘ H.target ∘ s) ∧
      (m ≫ m) ⁻¹ᵁ (inter (compositeMorphismCover F F H).opens s).2 =
        inter (fun i => m ⁻¹ᵁ (m ⁻¹ᵁ K.U i)) (F.target ∘ H.target ∘ s) := by
  have htarget : (inter (compositeMorphismCover F F H).opens s).2 =
      inter K.U (F.target ∘ H.target ∘ s) := by
    simp only [inter_eq_iInf, Prod.snd_iInf, MorphismCover.opens] <;> rfl
  refine ⟨?_, ?_, htarget, ?_⟩
  · simp only [inter_eq_iInf, Prod.fst_iInf, MorphismCover.opens] <;> rfl
  · simp only [inter_eq_iInf, Prod.snd_iInf, MorphismCover.opens, Function.comp_apply]
  · rw [htarget, Scheme.Hom.comp_preimage]
    rw [AbelianDeformUnpolarized.AbelianDeformTangentCoordinates.preimage_inter,
      AbelianDeformUnpolarized.AbelianDeformTangentCoordinates.preimage_inter]

private theorem compositePullback_tensorCoefficient_square
    {k S A B A₀ B₀ I : Type u} [CommRing k] [CommRing S]
    [AddCommGroup A] [AddCommGroup B] [Module S A] [Module S B]
    [AddCommGroup A₀] [AddCommGroup B₀] [Module k A₀] [Module k B₀]
    [AddCommGroup I] [Module S I] [Module k I]
    (f : B →ₗ[S] A) (f₀ : B₀ →ₗ[k] A₀) (rA : A → A₀) (rB : B → B₀)
    (cA : (A ⊗[S] I) →+ (A₀ ⊗[k] I)) (cB : (B ⊗[S] I) →+ (B₀ ⊗[k] I))
    (hcA : ∀ a i, cA (a ⊗ₜ[S] i) = rA a ⊗ₜ[k] i)
    (hcB : ∀ b i, cB (b ⊗ₜ[S] i) = rB b ⊗ₜ[k] i)
    (hsq : ∀ b, rA (f b) = f₀ (rB b)) (t : B ⊗[S] I) :
    cA (TensorProduct.map f (LinearMap.id : I →ₗ[S] I) t) =
      TensorProduct.map f₀ (LinearMap.id : I →ₗ[k] I) (cB t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul b i =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, hcA, hcB, hsq]
  | add x y hx hy =>
      simp only [map_add, hx, hy]

private theorem compositePrecompose_descended
    {T L T₀ L₀ M M₀ : Type u}
    (rT : T → T₀) (rL : L → L₀) (g : T → L) (g₀ : T₀ → L₀)
    (c₁ c₂ : M → M₀) (d : T → M) (b : L → M) (d₀ : T₀ → M₀) (b₀ : L₀ → M₀)
    (hsurj : Function.Surjective rT) (hsq : ∀ a, rL (g a) = g₀ (rT a))
    (hcoef : ∀ x, c₁ x = c₂ x)
    (hd : ∀ a, d₀ (rT a) = c₂ (d a)) (hb : ∀ a, b₀ (rL a) = c₁ (b a))
    (hcomp : ∀ a, d a = b (g a)) (a : T₀) :
    b₀ (g₀ a) = d₀ a := by
  obtain ⟨x, rfl⟩ := hsurj a
  rw [← hsq x, hb, hcoef, hd, hcomp]

private theorem compositeTupleSections_projection
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    {W W' V : X.Opens} {T T' L : Y.Opens}
    (eW : W' = W) (eT : T' = T) (hL : L ≤ T) (hV : W ≤ V)
    (h : W' ≤ f ⁻¹ᵁ T') (hmid : V ≤ f ⁻¹ᵁ L) :
    Y.presheaf.map (eqToHom eT).op ≫ f.appLE T' W' h =
      (Y.presheaf.map (homOfLE hL).op ≫ f.appLE L V hmid) ≫
        X.presheaf.map (eqToHom eW ≫ homOfLE hV).op := by
  rw [Scheme.Hom.map_appLE, Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]

section

open AbelianDeformCohomology (structureSections)
open AbelianDeformUnpolarized.AbelianDeformAffineCoordinatesProofs (affineOpenOver_comp)
open AbelianDeformUnpolarized.AbelianDeformClosedFibreProofs
open AbelianDeformUnpolarized.AbelianDeformTangentCoordinates (cechMapIso)
open AbelianDeformUnpolarized.AbelianDeformTangentCoordinatesIsoChecks (cechMapIso_hom_f_comp_π)

local instance {k : Type u} [CommRing k] : HasProducts.{u} (ModuleCat.{u} k) :=
  fun D => ModuleCat.hasLimitsOfShape (J := Discrete D) (R := k)

private noncomputable def compositeTupleAffinePair
    {X : Scheme.{u}} [X.IsSeparated] {m : X ⟶ X} {K : X.OrderedAffineCover}
    (F : MorphismCover m K K) (H : MorphismCover m F.cover F.cover)
    (s : Fin 2 → H.cover.ι) :
    CompositeAffinePair m (inter F.opens (H.source.index ∘ s))
      (inter F.opens (H.target ∘ s))
      (inter (compositeMorphismCover F F H).opens s).1
      (inter (compositeMorphismCover F F H).opens s).2 := by
  let t := H.target ∘ s
  let b := H.source.index ∘ s
  let E := inter (compositeMorphismCover F F H).opens s
  let B' := inter F.opens b
  let C' := inter F.opens t
  let V := B'.2 ⊓ C'.1
  obtain ⟨hEsource, hHtarget, hEtarget, _⟩ := compositeTupleOpen_components F H s
  change E.1 = inter H.cover.U s at hEsource
  have hHC : (inter H.opens s).2 = C'.1 := hHtarget.trans (by
    simp only [C', inter_eq_iInf, Prod.fst_iInf] <;> rfl)
  change E.2 = inter K.U (F.target ∘ t) at hEtarget
  have hB : E.1 ≤ B'.1 := by
    rw [hEsource]
    simp only [B', inter_eq_iInf, Prod.fst_iInf]
    change (⨅ i, H.cover.U (s i)) ≤ ⨅ i, F.cover.U (H.source.index (s i))
    exact iInf_mono fun i => H.source.le_open (s i)
  have hC : E.1 ≤ m ⁻¹ᵁ C'.1 := by
    have h : E.1 = (inter H.opens s).1 := hEsource.trans (by
      simp only [inter_eq_iInf, Prod.fst_iInf] <;> rfl)
    rw [h, ← hHC]
    exact inter_opens_le_preimage H s
  have hBC : B'.1 ≤ m ⁻¹ᵁ B'.2 := inter_opens_le_preimage F b
  have hV₁ : E.1 ≤ m ⁻¹ᵁ V := by
    change E.1 ≤ m ⁻¹ᵁ (B'.2 ⊓ C'.1)
    rw [Scheme.Hom.preimage_inf]
    exact le_inf (hB.trans hBC) hC
  have hEC : E.2 = C'.2 := hEtarget.trans (by
    simp only [C', inter_eq_iInf, Prod.snd_iInf, Function.comp_apply] <;> rfl)
  have hV₂ : V ≤ m ⁻¹ᵁ E.2 := by
    rw [hEC]
    exact inf_le_right.trans (inter_opens_le_preimage F t)
  have hsrc : IsAffineOpen E.1 := by
    rw [hEsource]
    rw [inter_eq_iInf]
    exact IsAffineOpen.iInf fun i => H.cover.isAffineOpen (s i)
  have hmid : IsAffineOpen V := by
    change IsAffineOpen (B'.2 ⊓ C'.1)
    apply IsAffineOpen.inf
    · simp only [B', inter_eq_iInf, Prod.snd_iInf]
      change IsAffineOpen (⨅ i, K.U (F.target (b i)))
      exact IsAffineOpen.iInf fun i => K.isAffineOpen (F.target (b i))
    · simp only [C', inter_eq_iInf, Prod.fst_iInf]
      change IsAffineOpen (⨅ i, F.cover.U (t i))
      exact IsAffineOpen.iInf fun i => F.cover.isAffineOpen (t i)
  have htgt : IsAffineOpen E.2 := by
    rw [hEtarget]
    rw [inter_eq_iInf]
    exact IsAffineOpen.iInf fun i => K.isAffineOpen (F.target (t i))
  exact ⟨V, hB, inf_le_left, inf_le_right, hEC.le, hsrc, hmid, htgt, hV₁, hV₂⟩

set_option maxHeartbeats 400000 in
/-- The coherent summand of a composite moves the source coefficients along the first
factor on the closed fibre. -/
private theorem composite_pullback_cochain_coords
    {k S : Type u} [Field k] [CommRing S] [Algebra k S]
    (ρ : S →ₐ[k] k) (I : Ideal S) (hI : I * RingHom.ker ρ.toRingHom = ⊥)
    (X₀ : CommGrp (Over (Spec (CommRingCat.of k)))) {X : Scheme.{u}}
    [X.IsSeparated] [X₀.X.left.IsSeparated]
    (p : X ⟶ Spec (CommRingCat.of S)) (φ : X₀.X.left ⟶ X)
    (hφ : IsPullback φ X₀.X.hom p (σ[(ρ : S →+* k)]))
    (m : X ⟶ X) (hm : m ≫ p = p)
    (m₀ : X₀.X ⟶ X₀.X) (hm₀ : m₀.left ≫ φ = φ ≫ m)
    {K : X.OrderedAffineCover} (F : MorphismCover m K K)
    (H : MorphismCover m F.cover F.cover)
    (hAffine : ∀ U : X.Opens, IsAffineOpen U → IsAffineOpen (φ ⁻¹ᵁ U))
    {U : X₀.X.left.Opens} (hU : IsAffineOpen U)
    (ε : letI := sectionAlg X₀.X.hom U; Γ(X₀.X.left, U) →ₐ[k] k)
    (hunit : letI := sectionAlg X₀.X.hom U
      ∀ (A : Type u) [CommRing A] [Algebra k A],
        letI := commGroupOfPoints (affineOver k A) X₀
        affineOverMap ((Algebra.ofId k A).comp ε) ≫ affineOpenOver X₀.X hU = 1)
    (coordinates : letI := sectionAlg X₀.X.hom U
      AugmentationDerivationCoordinates (I := I) ε)
    (e₁ : letI := sectionAlg X₀.X.hom U
      AlongCoordinateFamily (ρ : S →+* k) coordinates.coefficients X₀.X p I φ m)
    (he₁ : IsAlongTensorCoordinates ρ I X₀ p φ m m₀ hU ε hunit coordinates e₁)
    (e₂ : letI := sectionAlg X₀.X.hom U
      AlongCoordinateFamily (ρ : S →+* k) coordinates.coefficients X₀.X p I φ (m ≫ m))
    (he₂ : IsAlongTensorCoordinates ρ I X₀ p φ (m ≫ m) (m₀ ≫ m₀) hU ε hunit coordinates e₂) :
    letI : HasProducts.{u} (ModuleCat.{u} S) :=
      fun D => ModuleCat.hasLimitsOfShape (J := Discrete D) (R := S)
    letI := sectionAlg X₀.X.hom U
    let J := compositeMorphismCover F F H
    let A_F := preimageOrderedAffineCover φ hAffine F.cover
    let A_J := preimageOrderedAffineCover φ hAffine J.cover
    let M := morphismCech (p := p) (q := p) m I F
    let N := morphismCech (p := p) (q := p) (m ≫ m) I J
    let B := derivationsAlongPresheaf (p := p) (q := p) (m ≫ m) I
    let C := derivationsAlongPresheaf (p := p) (q := p) m I
    let G := coefficientFunctor (ρ : S →+* k) coordinates.coefficients
    ∀ (P : CechPullback m₀ A_F A_J) (hP : P.chart = H.target)
      (z : M.cycles 1) (v' : N.cycles 1),
      (∀ (s : Fin 2 → H.cover.ι) (Q : AffinePair (m ≫ m) (inter J.opens s))
        (V : X.Opens) (hV : V ≤ Q.source)
        (L : CompositeAffinePair m (inter F.opens (H.source.index ∘ s))
          (inter F.opens (H.target ∘ s)) V Q.target) (a : Γ(X, Q.target)),
        let d := (cechπ J.opens B 1 s).hom
        let c := (cechπ F.opens C 1 (H.target ∘ s)).hom ((M.iCycles 1).hom z)
        restrictIdealCoefficient p I hV (((d ((N.iCycles 1).hom v')).val Q).val a) =
          (compositionPullback hm I L c).val a) →
      ((morphismCechIso (ρ : S →+* k) coordinates.coefficients X₀.X p I φ hAffine
        (m ≫ m) J e₂ he₂.natural).hom.f 1).hom ((N.iCycles 1).hom v') =
      (G.map (P.cochain.f 1)).hom
        (((morphismCechIso (ρ : S →+* k) coordinates.coefficients X₀.X p I φ hAffine
          m F e₁ he₁.natural).hom.f 1).hom ((M.iCycles 1).hom z)) := by
  letI : HasProducts.{u} (ModuleCat.{u} S) :=
    fun D => ModuleCat.hasLimitsOfShape (J := Discrete D) (R := S)
  letI := sectionAlg X₀.X.hom U
  intro J A_F A_J M N B C G P hP z v' hv'
  obtain ⟨chart, mapsTo, tupleMapsTo, cochain, component⟩ := P
  change chart = H.target at hP
  subst chart
  let P : CechPullback m₀ A_F A_J := ⟨H.target, mapsTo, tupleMapsTo, cochain, component⟩
  let Q₀ := structureSections X₀.X
  let T := coordinates.coefficients
  let x := ((morphismCechIso (ρ : S →+* k) T X₀.X p I φ hAffine
    (m ≫ m) J e₂ he₂.natural).hom.f 1).hom ((N.iCycles 1).hom v')
  let y := ((morphismCechIso (ρ : S →+* k) T X₀.X p I φ hAffine
    m F e₁ he₁.natural).hom.f 1).hom ((M.iCycles 1).hom z)
  change x = (G.map (P.cochain.f 1)).hom y
  let eJ := cechMapIso G A_J.U Q₀
  have hinj : Function.Injective (eJ.hom.f 1).hom :=
    (ModuleCat.mono_iff_injective _).mp
      (show Mono (HomologicalComplex.Hom.isoApp eJ 1).hom from inferInstance)
  apply hinj
  apply (cochain_projections_bijective A_J.U (Q₀ ⋙ G) 1).1
  funext s
  have hπJ := cechMapIso_hom_f_comp_π G A_J.U Q₀ 1 s
  change ((eJ.hom.f 1 ≫ cechπ A_J.U (Q₀ ⋙ G) 1 s).hom x) =
    ((eJ.hom.f 1 ≫ cechπ A_J.U (Q₀ ⋙ G) 1 s).hom ((G.map (P.cochain.f 1)).hom y))
  rw [hπJ]
  let t := H.target ∘ s
  let b := H.source.index ∘ s
  let E := inter J.opens s
  let B' := inter F.opens b
  let C' := inter F.opens t
  let L := compositeTupleAffinePair F H s
  let V := L.middle
  let Q : AffinePair (m ≫ m) E :=
    ⟨E.1, E.2, le_rfl, le_rfl, L.affine_source, L.affine_target, L.le_preimage⟩
  have hsrc := Q.affine_source
  have htgt := Q.affine_target
  have hmid := L.affine_middle
  have hV₁ := L.le_firstPreimage
  have hV₂ := L.le_secondPreimage
  have hcφ (W Z : X.Opens) (h : W ≤ m ⁻¹ᵁ Z) : φ ⁻¹ᵁ W ≤ m₀.left ⁻¹ᵁ (φ ⁻¹ᵁ Z) := by
    rw [← Scheme.Hom.comp_preimage, hm₀, Scheme.Hom.comp_preimage]
    exact φ.preimage_mono h
  have h₁ := hcφ _ _ hV₁
  have h₂ := hcφ _ _ hV₂
  have h₁₂ : φ ⁻¹ᵁ E.1 ≤ (m₀ ≫ m₀).left ⁻¹ᵁ (φ ⁻¹ᵁ E.2) :=
    h₁.trans (m₀.left.preimage_mono h₂)
  have hm₁₂ : (m ≫ m) ≫ p = p := by rw [Category.assoc, hm, hm]
  have hw₁₂ : (m₀ ≫ m₀).left ≫ φ = φ ≫ (m ≫ m) := by
    change (m₀.left ≫ m₀.left) ≫ φ = _
    rw [Category.assoc, hm₀, ← Category.assoc, hm₀, Category.assoc]
  obtain ⟨cE, hcE, hdE⟩ := exists_closedFibre_derivations_on_sections (m ≫ m)
    (m₀ ≫ m₀).left φ φ hm₁₂ (m₀ ≫ m₀).w hw₁₂ hsrc htgt Q.le_preimage h₁₂ ρ I hI hφ hφ
  obtain ⟨cV, hcV, hdV⟩ := exists_closedFibre_derivations_on_sections m
    m₀.left φ φ hm m₀.w hm₀ hmid htgt L.le_secondPreimage h₂ ρ I hI hφ hφ
  let d := (cechπ J.opens B 1 s).hom ((N.iCycles 1).hom v')
  let c := (cechπ F.opens C 1 t).hom ((M.iCycles 1).hom z)
  obtain ⟨d₀, hd₀⟩ := hdE (d.val Q)
  obtain ⟨c₀, hc₀⟩ := hdV (c.val L.second)
  letI := sectionAlg p E.1
  letI := sectionAlg p V
  letI := sectionAlg p E.2
  letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ E.1)
  letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ V)
  letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ E.2)
  let f := pullSections m₀.left m₀.w h₁
  let g := pullSections m₀.left m₀.w h₂
  let q := pullSections (m₀ ≫ m₀).left (m₀ ≫ m₀).w h₁₂
  let l := TensorProduct.map f.toLinearMap (LinearMap.id : I →ₗ[k] I)
  have hcoef (a : Γ(X, V) ⊗[S] I) :
      cE (pullCompositionCoefficient hm I hV₁ a) = l (cV a) := by
    exact compositePullback_tensorCoefficient_square
      (pullSections m hm hV₁).toLinearMap f.toLinearMap _ _ cE.toAddMonoidHom cV.toAddMonoidHom
      hcE hcV (closedFibre_pullSections_appLE m m₀.left φ φ hm m₀.w hm₀ hV₁ h₁) a
  have hrestrict (a : Γ(X, E.1) ⊗[S] I) :
      restrictIdealCoefficient p I (le_rfl : E.1 ≤ E.1) a = a := by
    induction a using TensorProduct.induction_on with
    | zero => exact map_zero _
    | add a b ha hb => rw [map_add, ha, hb]
    | tmul a i =>
      simp only [restrictIdealCoefficient, TensorProduct.map_tmul, LinearMap.id_apply]
      exact congrArg (· ⊗ₜ[S] i) (ConcreteCategory.congr_hom (X.presheaf.map_id _) a)
  have hderiv (a : Γ(X₀.X.left, φ ⁻¹ᵁ E.2)) : l (c₀ a) = d₀ a := by
    obtain ⟨a, rfl⟩ := closedFibre_appLE_surjective p X₀.X.hom φ ρ hφ E.2 htgt a
    have ha := hv' s Q E.1 le_rfl L a
    change restrictIdealCoefficient p I le_rfl ((d.val Q).val a) =
      pullCompositionCoefficient hm I hV₁ ((c.val L.second).val a) at ha
    rw [hrestrict] at ha
    rw [hc₀, hd₀, ha, hcoef]
  letI : Algebra Γ(X₀.X.left, φ ⁻¹ᵁ E.2) Γ(X₀.X.left, φ ⁻¹ᵁ V) :=
    g.toRingHom.toAlgebra
  letI : Algebra Γ(X₀.X.left, φ ⁻¹ᵁ E.2) Γ(X₀.X.left, φ ⁻¹ᵁ E.1) :=
    q.toRingHom.toAlgebra
  letI := IsScalarTower.of_algHom g
  letI := IsScalarTower.of_algHom q
  have hfbase (a : Γ(X₀.X.left, φ ⁻¹ᵁ E.2)) : f (g a) = q a :=
    ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE m₀.left m₀.left
      (φ ⁻¹ᵁ E.2) (φ ⁻¹ᵁ V) (φ ⁻¹ᵁ E.1) h₂ h₁) a
  let rE := eqToHom (preimage_inter_opens_fst φ J s).symm
  let rC := eqToHom (preimage_inter_opens_fst φ F t).symm
  let rV := homOfLE (φ.preimage_mono L.le_secondSource)
  let uE := (e₂ E (inter_opens_le_preimage J s) (hAffine _ hsrc)).hom.hom d
  have hCaff : IsAffineOpen (φ ⁻¹ᵁ C'.1) := hAffine _ (by
    change IsAffineOpen (inter F.opens t).1
    rw [inter_eq_iInf, Prod.fst_iInf]
    exact IsAffineOpen.iInf fun i => F.cover.isAffineOpen (t i))
  let uC := (e₁ C' (inter_opens_le_preimage F t) hCaff).hom.hom c
  have hEchart := he₂.chart E (inter_opens_le_preimage J s) (hAffine _ hsrc)
    Q (hAffine _ htgt) h₁₂ cE.toAddMonoidHom hcE d d₀ hd₀
  have hCchart := he₁.chart C' (inter_opens_le_preimage F t) hCaff
    L.second (hAffine _ htgt) h₂ cV.toAddMonoidHom hcV c c₀ hc₀
  let mf := ModuleCat.ofHom f.toLinearMap
  have hlocal : uE = ((G.map (Q₀.map rV.op ≫ mf)).hom uC) := by
    have hid : (homOfLE (φ.preimage_mono (le_rfl : E.1 ≤ E.1))).op =
        𝟙 (Opposite.op (φ ⁻¹ᵁ E.1)) := Subsingleton.elim _ _
    have hres : ((Q₀ ⋙ G).map (homOfLE (φ.preimage_mono (le_rfl : E.1 ≤ E.1))).op).hom uE =
        uE := ConcreteCategory.congr_hom
      ((congrArg (Q₀ ⋙ G).map hid).trans ((Q₀ ⋙ G).map_id _)) uE
    have hE' : coordinates.equiv Γ(X₀.X.left, φ ⁻¹ᵁ E.1) uE =
        translatedAffineChartCoordinates X₀ (affineOpenOver X₀.X hU) ε (hunit _)
          (affineOpenOver X₀.X (hAffine _ htgt)) d₀ := by
      exact (congrArg (coordinates.equiv Γ(X₀.X.left, φ ⁻¹ᵁ E.1)) hres).symm.trans hEchart
    exact (compositePullback_chartTensor X₀ (affineOpenOver X₀.X hU) ε hunit coordinates
      (affineOpenOver X₀.X (hAffine _ htgt)) f c₀ d₀ hfbase hderiv _ _ hCchart hE').trans
        (ConcreteCategory.congr_hom (G.map_comp (Q₀.map rV.op) mf).symm uC)
  letI := sectionAlg X₀.X.hom (inter A_J.U s)
  letI := sectionAlg X₀.X.hom (inter A_F.U t)
  have htuple : inter A_J.U s ≤ m₀.left ⁻¹ᵁ inter A_F.U t := P.tupleMapsTo 1 s
  let ps : Q₀.obj (Opposite.op (inter A_F.U t)) ⟶ Q₀.obj (Opposite.op (inter A_J.U s)) :=
    ModuleCat.ofHom (pullSections m₀.left m₀.w htuple).toLinearMap
  have hPπ : P.cochain.f 1 ≫ cechπ A_J.U Q₀ 1 s = cechπ A_F.U Q₀ 1 t ≫ ps :=
    ModuleCat.hom_ext (LinearMap.ext fun a => P.component_apply 1 s a)
  have hsec : Q₀.map rC.op ≫ ps = (Q₀.map rV.op ≫ mf) ≫ Q₀.map rE.op := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    have hmap : X₀.X.left.presheaf.map rC.op ≫ m₀.left.appLE _ _ htuple =
        (X₀.X.left.presheaf.map rV.op ≫ m₀.left.appLE _ _ h₁) ≫
          X₀.X.left.presheaf.map rE.op := by
      have he : eqToHom (preimage_inter_opens_fst φ J s).symm ≫
          homOfLE (le_rfl : φ ⁻¹ᵁ E.1 ≤ φ ⁻¹ᵁ E.1) = rE := Subsingleton.elim _ _
      have hs := compositeTupleSections_projection m₀.left
        (preimage_inter_opens_fst φ J s).symm (preimage_inter_opens_fst φ F t).symm
        (φ.preimage_mono L.le_secondSource) le_rfl htuple h₁
      rw [he] at hs
      exact hs
    exact ConcreteCategory.congr_hom hmap a
  let πC := cechπ A_F.U Q₀ 1 t
  let πE := cechπ A_J.U Q₀ 1 s
  have hx : (G.map πE).hom x = (G.map (Q₀.map rE.op)).hom uE :=
    ConcreteCategory.congr_hom (morphismCechIso_hom_f_comp_π (ρ : S →+* k) T
      X₀.X p I φ hAffine (m ≫ m) J e₂ he₂.natural 1 s (hAffine _ hsrc)) _
  have hy : (G.map πC).hom y = (G.map (Q₀.map rC.op)).hom uC :=
    ConcreteCategory.congr_hom (morphismCechIso_hom_f_comp_π (ρ : S →+* k) T
      X₀.X p I φ hAffine m F e₁ he₁.natural 1 t hCaff) _
  have hu : (G.map (Q₀.map rE.op)).hom uE = (G.map (Q₀.map rC.op ≫ ps)).hom uC :=
    (congrArg (G.map (Q₀.map rE.op)).hom hlocal).trans
      ((ConcreteCategory.congr_hom (G.map_comp (Q₀.map rV.op ≫ mf) (Q₀.map rE.op)).symm uC).trans
        (congrArg (fun f => (G.map f).hom uC) hsec.symm))
  have hp : (G.map (Q₀.map rC.op ≫ ps)).hom uC = (G.map (πC ≫ ps)).hom y :=
    (ConcreteCategory.congr_hom (G.map_comp (Q₀.map rC.op) ps) uC).trans
      ((congrArg (G.map ps).hom hy.symm).trans (ConcreteCategory.congr_hom (G.map_comp πC ps).symm y))
  have hq : (G.map (πC ≫ ps)).hom y = (G.map πE).hom ((G.map (P.cochain.f 1)).hom y) :=
    (congrArg (fun f => (G.map f).hom y) hPπ.symm).trans
      (ConcreteCategory.congr_hom (G.map_comp (P.cochain.f 1) πE) y)
  exact hx.trans (hu.trans (hp.trans hq))

set_option maxHeartbeats 400000 in
/-- The Lie summand of a composite precomposes the first chart derivation by the second
factor on the closed fibre. -/
private theorem composite_precompose_cochain_coords
    {k S : Type u} [Field k] [CommRing S] [Algebra k S]
    (ρ : S →ₐ[k] k) (I : Ideal S) (hI : I * RingHom.ker ρ.toRingHom = ⊥)
    (X₀ : CommGrp (Over (Spec (CommRingCat.of k)))) {X : Scheme.{u}}
    [X.IsSeparated] [X₀.X.left.IsSeparated]
    (p : X ⟶ Spec (CommRingCat.of S)) (φ : X₀.X.left ⟶ X)
    (hφ : IsPullback φ X₀.X.hom p (σ[(ρ : S →+* k)]))
    (m : X ⟶ X) (hm : m ≫ p = p)
    (m₀ : X₀.X ⟶ X₀.X) [IsMonHom m₀] (hm₀ : m₀.left ≫ φ = φ ≫ m)
    {K : X.OrderedAffineCover} (F : MorphismCover m K K)
    (H : MorphismCover m F.cover F.cover)
    (hAffine : ∀ U : X.Opens, IsAffineOpen U → IsAffineOpen (φ ⁻¹ᵁ U))
    {U : X₀.X.left.Opens} (hU : IsAffineOpen U)
    (ε : letI := sectionAlg X₀.X.hom U; Γ(X₀.X.left, U) →ₐ[k] k)
    (hunit : letI := sectionAlg X₀.X.hom U
      ∀ (A : Type u) [CommRing A] [Algebra k A],
        letI := commGroupOfPoints (affineOver k A) X₀
        affineOverMap ((Algebra.ofId k A).comp ε) ≫ affineOpenOver X₀.X hU = 1)
    (coordinates : letI := sectionAlg X₀.X.hom U
      AugmentationDerivationCoordinates (I := I) ε)
    (e₁ : letI := sectionAlg X₀.X.hom U
      AlongCoordinateFamily (ρ : S →+* k) coordinates.coefficients X₀.X p I φ m)
    (he₁ : IsAlongTensorCoordinates ρ I X₀ p φ m m₀ hU ε hunit coordinates e₁)
    (e₂ : letI := sectionAlg X₀.X.hom U
      AlongCoordinateFamily (ρ : S →+* k) coordinates.coefficients X₀.X p I φ (m ≫ m))
    (he₂ : IsAlongTensorCoordinates ρ I X₀ p φ (m ≫ m) (m₀ ≫ m₀) hU ε hunit coordinates e₂)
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
    letI : HasProducts.{u} (ModuleCat.{u} S) :=
      fun D => ModuleCat.hasLimitsOfShape (J := Discrete D) (R := S)
    letI := sectionAlg X₀.X.hom U
    let J := compositeMorphismCover F F H
    let A_F := preimageOrderedAffineCover φ hAffine F.cover
    let A_J := preimageOrderedAffineCover φ hAffine J.cover
    let M := morphismCech (p := p) (q := p) m I F
    let N := morphismCech (p := p) (q := p) (m ≫ m) I J
    let B := derivationsAlongPresheaf (p := p) (q := p) (m ≫ m) I
    let C := derivationsAlongPresheaf (p := p) (q := p) m I
    let G := coefficientFunctor (ρ : S →+* k) coordinates.coefficients
    let D : coordinates.coefficients ⟶ coordinates.coefficients := ModuleCat.ofHom
      (eL.toLinearMap ∘ₗ
        (AbelianDeformGeneratorUnit7Tangent.tangentDifferential m₀ (MonObj.one_comp m₀)).rTensor I ∘ₗ
          eL.symm.toLinearMap)
    let τ := NatTrans.mapHomologicalComplex (Functor.whiskerRight
      ((MonoidalCategory.tensoringRight (ModuleCat.{u} k)).map D)
      (ModuleCat.restrictScalars (ρ : S →+* k))) (ComplexShape.up ℕ)
    ∀ (P : CechPullback (𝟙 X₀.X) A_F A_J) (hP : P.chart = H.source.index)
      (z : M.cycles 1) (v' : N.cycles 1),
      (∀ (s : Fin 2 → H.cover.ι) (Q : AffinePair (m ≫ m) (inter J.opens s))
        (V : X.Opens) (hV : V ≤ Q.source)
        (L : CompositeAffinePair m (inter F.opens (H.source.index ∘ s))
          (inter F.opens (H.target ∘ s)) V Q.target) (a : Γ(X, Q.target)),
        let d := (cechπ J.opens B 1 s).hom
        let c := (cechπ F.opens C 1 (H.source.index ∘ s)).hom ((M.iCycles 1).hom z)
        restrictIdealCoefficient p I hV (((d ((N.iCycles 1).hom v')).val Q).val a) =
          (compositionPrecompose hm I L c).val a) →
      ((morphismCechIso (ρ : S →+* k) coordinates.coefficients X₀.X p I φ hAffine
        (m ≫ m) J e₂ he₂.natural).hom.f 1).hom ((N.iCycles 1).hom v') =
      ((τ.app (structureCech X₀.X A_J)).f 1).hom ((G.map (P.cochain.f 1)).hom
        (((morphismCechIso (ρ : S →+* k) coordinates.coefficients X₀.X p I φ hAffine
          m F e₁ he₁.natural).hom.f 1).hom ((M.iCycles 1).hom z))) := by
  letI : HasProducts.{u} (ModuleCat.{u} S) :=
    fun D => ModuleCat.hasLimitsOfShape (J := Discrete D) (R := S)
  letI := sectionAlg X₀.X.hom U
  intro J A_F A_J M N B C G D τ P hP z v' hv'
  obtain ⟨chart, mapsTo, tupleMapsTo, cochain, component⟩ := P
  change chart = H.source.index at hP
  subst chart
  let P : CechPullback (𝟙 X₀.X) A_F A_J := ⟨H.source.index, mapsTo, tupleMapsTo, cochain, component⟩
  let Q₀ := structureSections X₀.X
  let T := coordinates.coefficients
  let x := ((morphismCechIso (ρ : S →+* k) T X₀.X p I φ hAffine
    (m ≫ m) J e₂ he₂.natural).hom.f 1).hom ((N.iCycles 1).hom v')
  let y := ((morphismCechIso (ρ : S →+* k) T X₀.X p I φ hAffine
    m F e₁ he₁.natural).hom.f 1).hom ((M.iCycles 1).hom z)
  let y' := ((τ.app (structureCech X₀.X A_J)).f 1).hom ((G.map (P.cochain.f 1)).hom y)
  change x = y'
  let eJ := cechMapIso G A_J.U Q₀
  have hinj : Function.Injective (eJ.hom.f 1).hom :=
    (ModuleCat.mono_iff_injective _).mp
      (show Mono (HomologicalComplex.Hom.isoApp eJ 1).hom from inferInstance)
  apply hinj
  apply (cochain_projections_bijective A_J.U (Q₀ ⋙ G) 1).1
  funext s
  have hπJ := cechMapIso_hom_f_comp_π G A_J.U Q₀ 1 s
  change ((eJ.hom.f 1 ≫ cechπ A_J.U (Q₀ ⋙ G) 1 s).hom x) =
    ((eJ.hom.f 1 ≫ cechπ A_J.U (Q₀ ⋙ G) 1 s).hom y')
  rw [hπJ]
  let t := H.target ∘ s
  let b := H.source.index ∘ s
  let E := inter J.opens s
  let B' := inter F.opens b
  let C' := inter F.opens t
  let L := compositeTupleAffinePair F H s
  let V := L.middle
  let Q : AffinePair (m ≫ m) E :=
    ⟨E.1, E.2, le_rfl, le_rfl, L.affine_source, L.affine_target, L.le_preimage⟩
  have hsrc := Q.affine_source
  have htgt := Q.affine_target
  have hmid := L.affine_middle
  have hV₁ := L.le_firstPreimage
  have hV₂ := L.le_secondPreimage
  have hcφ (W Z : X.Opens) (h : W ≤ m ⁻¹ᵁ Z) : φ ⁻¹ᵁ W ≤ m₀.left ⁻¹ᵁ (φ ⁻¹ᵁ Z) := by
    rw [← Scheme.Hom.comp_preimage, hm₀, Scheme.Hom.comp_preimage]
    exact φ.preimage_mono h
  have h₁ := hcφ _ _ hV₁
  have h₂ := hcφ _ _ hV₂
  have h₁₂ : φ ⁻¹ᵁ E.1 ≤ (m₀ ≫ m₀).left ⁻¹ᵁ (φ ⁻¹ᵁ E.2) :=
    h₁.trans (m₀.left.preimage_mono h₂)
  have hm₁₂ : (m ≫ m) ≫ p = p := by rw [Category.assoc, hm, hm]
  have hw₁₂ : (m₀ ≫ m₀).left ≫ φ = φ ≫ (m ≫ m) := by
    change (m₀.left ≫ m₀.left) ≫ φ = _
    rw [Category.assoc, hm₀, ← Category.assoc, hm₀, Category.assoc]
  obtain ⟨cE, hcE, hdE⟩ := exists_closedFibre_derivations_on_sections (m ≫ m)
    (m₀ ≫ m₀).left φ φ hm₁₂ (m₀ ≫ m₀).w hw₁₂ hsrc htgt Q.le_preimage h₁₂ ρ I hI hφ hφ
  obtain ⟨cV, hcV, hdV⟩ := exists_closedFibre_derivations_on_sections m
    m₀.left φ φ hm m₀.w hm₀ hsrc hmid L.le_firstPreimage h₁ ρ I hI hφ hφ
  let d := (cechπ J.opens B 1 s).hom ((N.iCycles 1).hom v')
  let c := (cechπ F.opens C 1 b).hom ((M.iCycles 1).hom z)
  obtain ⟨d₀, hd₀⟩ := hdE (d.val Q)
  obtain ⟨c₀, hc₀⟩ := hdV (c.val L.first)
  letI := sectionAlg p E.1
  letI := sectionAlg p V
  letI := sectionAlg p E.2
  letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ E.1)
  letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ V)
  letI := sectionAlg X₀.X.hom (φ ⁻¹ᵁ E.2)
  let f := pullSections m₀.left m₀.w h₁
  let g := pullSections m₀.left m₀.w h₂
  let q := pullSections (m₀ ≫ m₀).left (m₀ ≫ m₀).w h₁₂
  have hrestrict (a : Γ(X, E.1) ⊗[S] I) :
      restrictIdealCoefficient p I (le_rfl : E.1 ≤ E.1) a = a := by
    induction a using TensorProduct.induction_on with
    | zero => exact map_zero _
    | add a b ha hb => rw [map_add, ha, hb]
    | tmul a i =>
      simp only [restrictIdealCoefficient, TensorProduct.map_tmul, LinearMap.id_apply]
      exact congrArg (· ⊗ₜ[S] i) (ConcreteCategory.congr_hom (X.presheaf.map_id _) a)
  have hcoef (a : Γ(X, E.1) ⊗[S] I) : cV a = cE a := by
    induction a using TensorProduct.induction_on with
    | zero => exact cV.map_zero.trans cE.map_zero.symm
    | tmul a i => rw [hcV, hcE]
    | add a b ha hb => rw [cV.map_add, cE.map_add, ha, hb]
  have hderiv (a : Γ(X₀.X.left, φ ⁻¹ᵁ E.2)) : c₀ (g a) = d₀ a := by
    refine compositePrecompose_descended _ _ (pullSections m hm hV₂) g cV cE
      (d.val Q).val (c.val L.first).val d₀ c₀
      (closedFibre_appLE_surjective p X₀.X.hom φ ρ hφ E.2 htgt)
      (closedFibre_pullSections_appLE m m₀.left φ φ hm m₀.w hm₀ hV₂ h₂)
      hcoef hd₀ hc₀ ?_ a
    intro x
    exact (hrestrict _).symm.trans (hv' s Q E.1 le_rfl L x)
  let A := Γ(X₀.X.left, φ ⁻¹ᵁ E.1)
  letI : Algebra Γ(X₀.X.left, φ ⁻¹ᵁ V) A := f.toRingHom.toAlgebra
  letI : Algebra Γ(X₀.X.left, φ ⁻¹ᵁ E.2) A := q.toRingHom.toAlgebra
  letI := IsScalarTower.of_algHom f
  letI := IsScalarTower.of_algHom q
  have hfbase (a : Γ(X₀.X.left, φ ⁻¹ᵁ E.2)) : f (g a) = q a :=
    ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE m₀.left m₀.left
      (φ ⁻¹ᵁ E.2) (φ ⁻¹ᵁ V) (φ ⁻¹ᵁ E.1) h₂ h₁) a
  let rE := eqToHom (preimage_inter_opens_fst φ J s).symm
  let rB := eqToHom (preimage_inter_opens_fst φ F b).symm
  let rV := homOfLE (φ.preimage_mono L.le_source)
  let uE := (e₂ E (inter_opens_le_preimage J s) (hAffine _ hsrc)).hom.hom d
  have hBaff : IsAffineOpen (φ ⁻¹ᵁ B'.1) := hAffine _ (by
    change IsAffineOpen (inter F.opens b).1
    rw [inter_eq_iInf, Prod.fst_iInf]
    exact IsAffineOpen.iInf fun i => F.cover.isAffineOpen (b i))
  let uB := (e₁ B' (inter_opens_le_preimage F b) hBaff).hom.hom c
  have hEchart := he₂.chart E (inter_opens_le_preimage J s) (hAffine _ hsrc)
    Q (hAffine _ htgt) h₁₂ cE.toAddMonoidHom hcE d d₀ hd₀
  have hBchart := he₁.chart B' (inter_opens_le_preimage F b) hBaff
    L.first (hAffine _ hmid) h₁ cV.toAddMonoidHom hcV c c₀ hc₀
  have hD : IsCoefficientDifferential X₀ m₀ hU ε hunit coordinates D :=
    compositePrecompose_coefficientDifferential X₀ m₀ hU ε hunit coordinates eL heL
  let v := (G.map (Q₀.map rV.op)).hom uB
  have hlocal : uE = LinearMap.lTensor A D.hom v := by
    have hid : (homOfLE (φ.preimage_mono (le_rfl : E.1 ≤ E.1))).op =
        𝟙 (Opposite.op (φ ⁻¹ᵁ E.1)) := Subsingleton.elim _ _
    have hres : ((Q₀ ⋙ G).map (homOfLE (φ.preimage_mono (le_rfl : E.1 ≤ E.1))).op).hom uE =
        uE := ConcreteCategory.congr_hom
      ((congrArg (Q₀ ⋙ G).map hid).trans ((Q₀ ⋙ G).map_id _)) uE
    have hE' : coordinates.equiv A uE =
        translatedAffineChartCoordinates X₀ (affineOpenOver X₀.X hU) ε (hunit A)
          (affineOpenOver X₀.X (hAffine _ htgt)) d₀ := by
      exact (congrArg (coordinates.equiv A) hres).symm.trans hEchart
    exact compositePrecompose_chartTensor X₀ m₀ hU ε hunit coordinates D hD
      (affineOpenOver X₀.X (hAffine _ hmid)) (affineOpenOver X₀.X (hAffine _ htgt))
      g c₀ d₀ (affineOpenOver_comp m₀ (hAffine _ hmid) (hAffine _ htgt) h₂)
      hfbase hderiv v uE hBchart hE'
  letI := sectionAlg X₀.X.hom (inter A_J.U s)
  letI := sectionAlg X₀.X.hom (inter A_F.U b)
  let e : inter A_J.U s ≤ inter A_F.U b :=
    leOfHom (rE ≫ rV ≫ eqToHom (preimage_inter_opens_fst φ F b))
  have htuple : inter A_J.U s ≤ (𝟙 X₀.X.left) ⁻¹ᵁ inter A_F.U b := by
    rw [Scheme.Hom.id_preimage]
    exact e
  let ps : Q₀.obj (Opposite.op (inter A_F.U b)) ⟶ Q₀.obj (Opposite.op (inter A_J.U s)) :=
    ModuleCat.ofHom (pullSections (𝟙 X₀.X.left) (Category.id_comp X₀.X.hom) htuple).toLinearMap
  have hPπ : P.cochain.f 1 ≫ cechπ A_J.U Q₀ 1 s = cechπ A_F.U Q₀ 1 b ≫ ps :=
    ModuleCat.hom_ext (LinearMap.ext fun a => P.component_apply 1 s a)
  have hsec : Q₀.map rB.op ≫ ps = Q₀.map rV.op ≫ Q₀.map rE.op := by
    have hps : ps = Q₀.map (homOfLE e).op := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      exact DFunLike.congr_fun (pullSections_identity X₀.X.hom e htuple) a
    have hpaths : rB.op ≫ (homOfLE e).op = rV.op ≫ rE.op := Subsingleton.elim _ _
    rw [hps]
    exact (Q₀.map_comp rB.op (homOfLE e).op).symm.trans
      ((congrArg Q₀.map hpaths).trans (Q₀.map_comp rV.op rE.op))
  let coeffMap : G ⟶ G := Functor.whiskerRight
    ((MonoidalCategory.tensoringRight (ModuleCat.{u} k)).map D)
    (ModuleCat.restrictScalars (ρ : S →+* k))
  let atTuple := (coeffMap.app (Q₀.obj (Opposite.op (inter A_J.U s)))).hom
  have hlocal' : (G.map (Q₀.map rE.op)).hom uE =
      atTuple ((G.map (Q₀.map rE.op)).hom v) := by
    have hnat : (G.map (Q₀.map rE.op)).hom (LinearMap.lTensor A D.hom v) =
        atTuple ((G.map (Q₀.map rE.op)).hom v) :=
      ConcreteCategory.congr_hom (coeffMap.naturality (Q₀.map rE.op)).symm v
    exact (congrArg (G.map (Q₀.map rE.op)).hom hlocal).trans hnat
  have hproj (w) : (G.map (cechπ A_J.U Q₀ 1 s)).hom
      (((τ.app (structureCech X₀.X A_J)).f 1).hom w) =
      atTuple ((G.map (cechπ A_J.U Q₀ 1 s)).hom w) :=
    ConcreteCategory.congr_hom (coeffMap.naturality (cechπ A_J.U Q₀ 1 s)).symm w
  have hEπ : (G.map (cechπ A_J.U Q₀ 1 s)).hom x = (G.map (Q₀.map rE.op)).hom uE :=
    ConcreteCategory.congr_hom (morphismCechIso_hom_f_comp_π (ρ : S →+* k) T
      X₀.X p I φ hAffine (m ≫ m) J e₂ he₂.natural 1 s (hAffine _ hsrc)) _
  have hBπ : (G.map (cechπ A_F.U Q₀ 1 b)).hom y = (G.map (Q₀.map rB.op)).hom uB :=
    ConcreteCategory.congr_hom (morphismCechIso_hom_f_comp_π (ρ : S →+* k) T
      X₀.X p I φ hAffine m F e₁ he₁.natural 1 b hBaff) _
  have hrestrict : (G.map (Q₀.map rE.op)).hom v = (G.map (Q₀.map rB.op ≫ ps)).hom uB :=
    Eq.trans (ConcreteCategory.congr_hom (G.map_comp (Q₀.map rV.op) (Q₀.map rE.op)).symm uB)
      (congrArg (fun f => (G.map f).hom uB) hsec.symm)
  have hsource : (G.map (Q₀.map rB.op ≫ ps)).hom uB =
      (G.map (cechπ A_F.U Q₀ 1 b ≫ ps)).hom y :=
    Eq.trans (ConcreteCategory.congr_hom (G.map_comp (Q₀.map rB.op) ps) uB)
      (Eq.trans (congrArg (G.map ps).hom hBπ.symm)
        (ConcreteCategory.congr_hom (G.map_comp (cechπ A_F.U Q₀ 1 b) ps).symm y))
  have htarget : (G.map (cechπ A_F.U Q₀ 1 b ≫ ps)).hom y =
      (G.map (cechπ A_J.U Q₀ 1 s)).hom ((G.map (P.cochain.f 1)).hom y) :=
    Eq.trans (congrArg (fun f => (G.map f).hom y) hPπ.symm)
      (ConcreteCategory.congr_hom (G.map_comp (P.cochain.f 1) (cechπ A_J.U Q₀ 1 s)) y)
  exact Eq.trans hEπ (Eq.trans hlocal'
    (Eq.trans (congrArg atTuple (Eq.trans hrestrict (Eq.trans hsource htarget)))
      (hproj ((G.map (P.cochain.f 1)).hom y)).symm))

open AbelianDeformCohomology (cechPullbackOfCharts)
open AbelianDeformUnpolarized.AbelianDeformAffineCoordinatesProofs (exists_affineOpenOver_unit)
open AbelianDeformUnpolarized.AbelianDeformTangentCoordinates
  (exists_closedFibre_derivationsAlongOn_tensorCoordinates)
open AbelianDeformUnpolarized.AbelianDeformGeneratorUnit7TransportProofs
  (exists_common_refinement refinementEquiv coverTransport coverTransport_spec coverTransport_trans
    coverTransport_self coverTransport_eq_onH onH_eq_coverTransport_pullbackOperator)
open AbelianDeformUnpolarized (exists_augmentation_derivation_tensorCoordinates)
open AbelianDeformGeneratorUnit7SplitSteps
  (coverLieTransport eq_coverLieTransport_of_refinement coverLieTransport_pullback_and_differential)

private theorem cochainHomology_eq_of_cycleImages
    {S : Type u} [CommRing S] {K L M : CochainComplex (ModuleCat.{u} S) ℕ}
    (f : K ⟶ M) (g : L ⟶ M) (x : K.cycles 1) (y : L.cycles 1)
    (h : (f.f 1).hom ((K.iCycles 1).hom x) = (g.f 1).hom ((L.iCycles 1).hom y)) :
    (HomologicalComplex.homologyMap f 1).hom ((K.homologyπ 1).hom x) =
      (HomologicalComplex.homologyMap g 1).hom ((L.homologyπ 1).hom y) := by
  have hcyc : (HomologicalComplex.cyclesMap f 1).hom x =
      (HomologicalComplex.cyclesMap g 1).hom y := by
    apply (ModuleCat.mono_iff_injective (M.iCycles 1)).mp inferInstance
    exact (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i f 1) x).trans
      (h.trans (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i g 1) y).symm)
  exact (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality f 1) x).trans
    ((congrArg (M.homologyπ 1).hom hcyc).trans
      (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality g 1) y).symm)

/-- `composite_pullback_cochain_coords` with the composite written `(j ≫ j).left`, the form used
by `closedFibre_composite_summands`. -/
private theorem composite_pullback_cochain_coords_left
    {k S : Type u} [Field k] [CommRing S] [Algebra k S]
    (ρ : S →ₐ[k] k) (I : Ideal S) (hI : I * RingHom.ker ρ.toRingHom = ⊥)
    (X₀ : CommGrp (Over (Spec (CommRingCat.of k)))) {Z : Scheme.{u}} {X : Over Z}
    [X.left.IsSeparated] [X₀.X.left.IsSeparated]
    (p : X.left ⟶ Spec (CommRingCat.of S)) (φ : X₀.X.left ⟶ X.left)
    (hφ : IsPullback φ X₀.X.hom p (σ[(ρ : S →+* k)]))
    (j : X ⟶ X) (hm : j.left ≫ p = p)
    (m₀ : X₀.X ⟶ X₀.X) (hm₀ : m₀.left ≫ φ = φ ≫ j.left)
    {K : X.left.OrderedAffineCover} (F : MorphismCover j.left K K)
    (H : MorphismCover j.left F.cover F.cover)
    (hAffine : ∀ U : X.left.Opens, IsAffineOpen U → IsAffineOpen (φ ⁻¹ᵁ U))
    {U : X₀.X.left.Opens} (hU : IsAffineOpen U)
    (ε : letI := sectionAlg X₀.X.hom U; Γ(X₀.X.left, U) →ₐ[k] k)
    (hunit : letI := sectionAlg X₀.X.hom U
      ∀ (A : Type u) [CommRing A] [Algebra k A],
        letI := commGroupOfPoints (affineOver k A) X₀
        affineOverMap ((Algebra.ofId k A).comp ε) ≫ affineOpenOver X₀.X hU = 1)
    (coordinates : letI := sectionAlg X₀.X.hom U
      AugmentationDerivationCoordinates (I := I) ε)
    (e₁ : letI := sectionAlg X₀.X.hom U
      AlongCoordinateFamily (ρ : S →+* k) coordinates.coefficients X₀.X p I φ j.left)
    (he₁ : IsAlongTensorCoordinates ρ I X₀ p φ j.left m₀ hU ε hunit coordinates e₁)
    (e₂ : letI := sectionAlg X₀.X.hom U
      AlongCoordinateFamily (ρ : S →+* k) coordinates.coefficients X₀.X p I φ (j ≫ j).left)
    (he₂ : IsAlongTensorCoordinates ρ I X₀ p φ (j ≫ j).left (m₀ ≫ m₀) hU ε hunit coordinates e₂) :
    letI : HasProducts.{u} (ModuleCat.{u} S) :=
      fun D => ModuleCat.hasLimitsOfShape (J := Discrete D) (R := S)
    letI := sectionAlg X₀.X.hom U
    let J := compositeMorphismCover F F H
    let A_F := preimageOrderedAffineCover φ hAffine F.cover
    let A_J := preimageOrderedAffineCover φ hAffine J.cover
    let M := morphismCech (p := p) (q := p) j.left I F
    let N := morphismCech (p := p) (q := p) (j ≫ j).left I J
    let B := derivationsAlongPresheaf (p := p) (q := p) (j ≫ j).left I
    let C := derivationsAlongPresheaf (p := p) (q := p) j.left I
    let G := coefficientFunctor (ρ : S →+* k) coordinates.coefficients
    ∀ (P : CechPullback m₀ A_F A_J) (hP : P.chart = H.target)
      (z : M.cycles 1) (v' : N.cycles 1),
      (∀ (s : Fin 2 → H.cover.ι) (Q : AffinePair (j ≫ j).left (inter J.opens s))
        (V : X.left.Opens) (hV : V ≤ Q.source)
        (L : CompositeAffinePair j.left (inter F.opens (H.source.index ∘ s))
          (inter F.opens (H.target ∘ s)) V Q.target) (a : Γ(X.left, Q.target)),
        let d := (cechπ J.opens B 1 s).hom
        let c := (cechπ F.opens C 1 (H.target ∘ s)).hom ((M.iCycles 1).hom z)
        restrictIdealCoefficient p I hV (((d ((N.iCycles 1).hom v')).val Q).val a) =
          (compositionPullback hm I L c).val a) →
      ((morphismCechIso (ρ : S →+* k) coordinates.coefficients X₀.X p I φ hAffine
        (j ≫ j).left J e₂ he₂.natural).hom.f 1).hom ((N.iCycles 1).hom v') =
      (G.map (P.cochain.f 1)).hom
        (((morphismCechIso (ρ : S →+* k) coordinates.coefficients X₀.X p I φ hAffine
          j.left F e₁ he₁.natural).hom.f 1).hom ((M.iCycles 1).hom z)) :=
  composite_pullback_cochain_coords ρ I hI X₀ p φ hφ j.left hm m₀ hm₀ F H hAffine hU ε hunit
    coordinates e₁ he₁ e₂ he₂

-- and against the comparison above.
set_option maxHeartbeats 400000 in
/-- `composite_precompose_cochain_coords` with the composite written `(j ≫ j).left`, the form used
by `closedFibre_composite_summands`. -/
private theorem composite_precompose_cochain_coords_left
    {k S : Type u} [Field k] [CommRing S] [Algebra k S]
    (ρ : S →ₐ[k] k) (I : Ideal S) (hI : I * RingHom.ker ρ.toRingHom = ⊥)
    (X₀ : CommGrp (Over (Spec (CommRingCat.of k)))) {Z : Scheme.{u}} {X : Over Z}
    [X.left.IsSeparated] [X₀.X.left.IsSeparated]
    (p : X.left ⟶ Spec (CommRingCat.of S)) (φ : X₀.X.left ⟶ X.left)
    (hφ : IsPullback φ X₀.X.hom p (σ[(ρ : S →+* k)]))
    (j : X ⟶ X) (hm : j.left ≫ p = p)
    (m₀ : X₀.X ⟶ X₀.X) [IsMonHom m₀] (hm₀ : m₀.left ≫ φ = φ ≫ j.left)
    {K : X.left.OrderedAffineCover} (F : MorphismCover j.left K K)
    (H : MorphismCover j.left F.cover F.cover)
    (hAffine : ∀ U : X.left.Opens, IsAffineOpen U → IsAffineOpen (φ ⁻¹ᵁ U))
    {U : X₀.X.left.Opens} (hU : IsAffineOpen U)
    (ε : letI := sectionAlg X₀.X.hom U; Γ(X₀.X.left, U) →ₐ[k] k)
    (hunit : letI := sectionAlg X₀.X.hom U
      ∀ (A : Type u) [CommRing A] [Algebra k A],
        letI := commGroupOfPoints (affineOver k A) X₀
        affineOverMap ((Algebra.ofId k A).comp ε) ≫ affineOpenOver X₀.X hU = 1)
    (coordinates : letI := sectionAlg X₀.X.hom U
      AugmentationDerivationCoordinates (I := I) ε)
    (e₁ : letI := sectionAlg X₀.X.hom U
      AlongCoordinateFamily (ρ : S →+* k) coordinates.coefficients X₀.X p I φ j.left)
    (he₁ : IsAlongTensorCoordinates ρ I X₀ p φ j.left m₀ hU ε hunit coordinates e₁)
    (e₂ : letI := sectionAlg X₀.X.hom U
      AlongCoordinateFamily (ρ : S →+* k) coordinates.coefficients X₀.X p I φ (j ≫ j).left)
    (he₂ : IsAlongTensorCoordinates ρ I X₀ p φ (j ≫ j).left (m₀ ≫ m₀) hU ε hunit coordinates e₂)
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
    letI : HasProducts.{u} (ModuleCat.{u} S) :=
      fun D => ModuleCat.hasLimitsOfShape (J := Discrete D) (R := S)
    letI := sectionAlg X₀.X.hom U
    let J := compositeMorphismCover F F H
    let A_F := preimageOrderedAffineCover φ hAffine F.cover
    let A_J := preimageOrderedAffineCover φ hAffine J.cover
    let M := morphismCech (p := p) (q := p) j.left I F
    let N := morphismCech (p := p) (q := p) (j ≫ j).left I J
    let B := derivationsAlongPresheaf (p := p) (q := p) (j ≫ j).left I
    let C := derivationsAlongPresheaf (p := p) (q := p) j.left I
    let G := coefficientFunctor (ρ : S →+* k) coordinates.coefficients
    let D : coordinates.coefficients ⟶ coordinates.coefficients := ModuleCat.ofHom
      (eL.toLinearMap ∘ₗ
        (AbelianDeformGeneratorUnit7Tangent.tangentDifferential m₀ (MonObj.one_comp m₀)).rTensor I ∘ₗ
          eL.symm.toLinearMap)
    let τ := NatTrans.mapHomologicalComplex (Functor.whiskerRight
      ((MonoidalCategory.tensoringRight (ModuleCat.{u} k)).map D)
      (ModuleCat.restrictScalars (ρ : S →+* k))) (ComplexShape.up ℕ)
    ∀ (P : CechPullback (𝟙 X₀.X) A_F A_J) (hP : P.chart = H.source.index)
      (z : M.cycles 1) (v' : N.cycles 1),
      (∀ (s : Fin 2 → H.cover.ι) (Q : AffinePair (j ≫ j).left (inter J.opens s))
        (V : X.left.Opens) (hV : V ≤ Q.source)
        (L : CompositeAffinePair j.left (inter F.opens (H.source.index ∘ s))
          (inter F.opens (H.target ∘ s)) V Q.target) (a : Γ(X.left, Q.target)),
        let d := (cechπ J.opens B 1 s).hom
        let c := (cechπ F.opens C 1 (H.source.index ∘ s)).hom ((M.iCycles 1).hom z)
        restrictIdealCoefficient p I hV (((d ((N.iCycles 1).hom v')).val Q).val a) =
          (compositionPrecompose hm I L c).val a) →
      ((morphismCechIso (ρ : S →+* k) coordinates.coefficients X₀.X p I φ hAffine
        (j ≫ j).left J e₂ he₂.natural).hom.f 1).hom ((N.iCycles 1).hom v') =
      ((τ.app (structureCech X₀.X A_J)).f 1).hom ((G.map (P.cochain.f 1)).hom
        (((morphismCechIso (ρ : S →+* k) coordinates.coefficients X₀.X p I φ hAffine
          j.left F e₁ he₁.natural).hom.f 1).hom ((M.iCycles 1).hom z))) :=
  composite_precompose_cochain_coords ρ I hI X₀ p φ hφ j.left hm m₀ hm₀ F H hAffine hU ε hunit
    coordinates e₁ he₁ e₂ he₂ eL heL

/-- A joint coordinate that agrees with `t` after every common refinement is the canonical
transport of `t`. -/
private theorem eq_coverLieTransport_of_forall_refinement
    {k : Type u} [Field k] {Y : Over (Spec (CommRingCat.of k))}
    [GrpObj Y] [IsSeparated Y.hom] {I T : Type u} [AddCommGroup I] [Module k I]
    [AddCommGroup T] [Module k T]
    (eL : (Lie Y (AbelianDeformGeneratorUnit7Tangent.groupLaw Y) ⊗[k] I) ≃ₗ[k] T)
    (A K₀ : Y.left.OrderedAffineCover) (t : (structureCech Y A).homology 1 ⊗[k] T)
    (o : ((structureCech Y K₀).homology 1 ⊗[k]
      Lie Y (AbelianDeformGeneratorUnit7Tangent.groupLaw Y)) ⊗[k] I)
    (h : ∀ {R : Y.left.OrderedAffineCover} (P₁ : CechPullback (𝟙 Y) A R)
      (P₂ : CechPullback (𝟙 Y) K₀ R),
      TensorProduct.map (TensorProduct.map (P₂.onH 1) LinearMap.id) LinearMap.id o =
        TensorProduct.map (TensorProduct.map (P₁.onH 1) LinearMap.id) LinearMap.id
          ((TensorProduct.assoc k _ _ _).symm (eL.symm.toLinearMap.lTensor _ t))) :
    o = coverLieTransport eL A K₀ t := by
  obtain ⟨R, ⟨P₁⟩, ⟨P₂⟩⟩ := exists_common_refinement A K₀
  exact eq_coverLieTransport_of_refinement eL P₁ P₂ t o
    (h P₁ P₂)

/-- The two summands of a composite defect in joint coordinates, over a fixed closed fibre: the
pulled-back summand is the coherent pullback of the class of `z`, and the precomposed summand is its
Lie differential. The coordinates `oM`, `oN` enter only through their comparison after a common
refinement (S4). Consumer: `invariant_degreeOne_composite_summands_aux`. Source: G34 v1.5 §2.1, TeX
lines 149–160 (moduli setting, checked against source). -/
private theorem closedFibre_composite_summands
    {k S : Type u} [Field k] [CommRing S] [Algebra k S]
    (ρ : S →ₐ[k] k) (I : Ideal S) (hI : I * RingHom.ker ρ.toRingHom = ⊥)
    (X₀ : CommGrp (Over (Spec (CommRingCat.of k)))) {Z : Scheme.{u}} {X : Over Z}
    [X.left.IsSeparated] [X₀.X.left.IsSeparated] [IsSeparated X₀.X.hom]
    (p : X.left ⟶ Spec (CommRingCat.of S)) (φ : X₀.X.left ⟶ X.left)
    (hφ : IsPullback φ X₀.X.hom p (σ[(ρ : S →+* k)]))
    (j : X ⟶ X) (hm : j.left ≫ p = p)
    (m₀ : X₀.X ⟶ X₀.X) [IsMonHom m₀] (hm₀ : m₀.left ≫ φ = φ ≫ j.left)
    {K : X.left.OrderedAffineCover} (F : MorphismCover j.left K K)
    (H : MorphismCover j.left F.cover F.cover)
    (hAffine : ∀ U : X.left.Opens, IsAffineOpen U → IsAffineOpen (φ ⁻¹ᵁ U))
    {U : X₀.X.left.Opens} (hU : IsAffineOpen U)
    (ε : letI := sectionAlg X₀.X.hom U; Γ(X₀.X.left, U) →ₐ[k] k)
    (hunit : letI := sectionAlg X₀.X.hom U
      ∀ (A : Type u) [CommRing A] [Algebra k A],
        letI := commGroupOfPoints (affineOver k A) X₀
        affineOverMap ((Algebra.ofId k A).comp ε) ≫ affineOpenOver X₀.X hU = 1)
    (coordinates : letI := sectionAlg X₀.X.hom U
      AugmentationDerivationCoordinates (I := I) ε)
    (e₁ : letI := sectionAlg X₀.X.hom U
      AlongCoordinateFamily (ρ : S →+* k) coordinates.coefficients X₀.X p I φ j.left)
    (he₁ : IsAlongTensorCoordinates ρ I X₀ p φ j.left m₀ hU ε hunit coordinates e₁)
    (e₂ : letI := sectionAlg X₀.X.hom U
      AlongCoordinateFamily (ρ : S →+* k) coordinates.coefficients X₀.X p I φ (j ≫ j).left)
    (he₂ : IsAlongTensorCoordinates ρ I X₀ p φ (j ≫ j).left (m₀ ≫ m₀) hU ε hunit coordinates e₂)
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
    (K₀ : X₀.X.left.OrderedAffineCover)
    (c₀ : (structureCech X₀.X K₀).homology 1 →ₗ[k] (structureCech X₀.X K₀).homology 1)
    (hc₀ : AbelianDeformGeneratorUnit7Coherent.IsPullbackOperator K₀ m₀ c₀)
    (l₀ : Lie X₀.X (AbelianDeformGeneratorUnit7Tangent.groupLaw X₀.X) →ₗ[k]
      Lie X₀.X (AbelianDeformGeneratorUnit7Tangent.groupLaw X₀.X))
    (hl₀ : ∀ v, (tangentPoint X₀.X (AbelianDeformGeneratorUnit7Tangent.groupLaw X₀.X) (l₀ v)).val =
      (tangentPoint X₀.X (AbelianDeformGeneratorUnit7Tangent.groupLaw X₀.X) v).val ≫ m₀.left) :
    letI : HasProducts.{u} (ModuleCat.{u} S) :=
      fun D => ModuleCat.hasLimitsOfShape (J := Discrete D) (R := S)
    letI := sectionAlg X₀.X.hom U
    let J := compositeMorphismCover F F H
    let A_F := preimageOrderedAffineCover φ hAffine F.cover
    let A_J := preimageOrderedAffineCover φ hAffine J.cover
    let M := morphismCech (p := p) (q := p) j.left I F
    let N := morphismCech (p := p) (q := p) (j ≫ j).left I J
    let B := derivationsAlongPresheaf (p := p) (q := p) (j ≫ j).left I
    let C := derivationsAlongPresheaf (p := p) (q := p) j.left I
    let G := coefficientFunctor (ρ : S →+* k) coordinates.coefficients
    let E := G.mapHomologicalComplex (ComplexShape.up ℕ)
    let eF := morphismCechIso (ρ : S →+* k) coordinates.coefficients X₀.X p I φ hAffine
      j.left F e₁ he₁.natural
    let eJ := morphismCechIso (ρ : S →+* k) coordinates.coefficients X₀.X p I φ hAffine
      (j ≫ j).left J e₂ he₂.natural
    let sH := fun (A : X₀.X.left.OrderedAffineCover)
        (t : (structureCech X₀.X A).homology 1 ⊗[k] coordinates.coefficients) =>
      (TensorProduct.assoc k _ _ _).symm (eL.symm.toLinearMap.lTensor _ t)
    ∀ (eH : ∀ C : CochainComplex (ModuleCat.{u} k) ℕ,
        (E.obj C).homology 1 ≃+ (C.homology 1 ⊗[k] coordinates.coefficients))
      (heHmap : ∀ (C C' : CochainComplex (ModuleCat.{u} k) ℕ) (f : C ⟶ C')
          (x : (E.obj C).homology 1),
        eH C' ((HomologicalComplex.homologyMap (E.map f) 1).hom x) =
          (HomologicalComplex.homologyMap f 1).hom.rTensor coordinates.coefficients (eH C x))
      (heHcoeff : ∀ (D : coordinates.coefficients ⟶ coordinates.coefficients)
        (C : CochainComplex (ModuleCat.{u} k) ℕ) (x : (E.obj C).homology 1),
        eH C ((HomologicalComplex.homologyMap ((NatTrans.mapHomologicalComplex
          (Functor.whiskerRight ((MonoidalCategory.tensoringRight (ModuleCat.{u} k)).map D)
            (ModuleCat.restrictScalars (ρ : S →+* k))) (ComplexShape.up ℕ)).app C) 1).hom x) =
          D.hom.lTensor _ (eH C x))
      (oM : M.homology 1 → ((structureCech X₀.X K₀).homology 1 ⊗[k]
        Lie X₀.X (AbelianDeformGeneratorUnit7Tangent.groupLaw X₀.X)) ⊗[k] I)
      (oN : N.homology 1 → ((structureCech X₀.X K₀).homology 1 ⊗[k]
        Lie X₀.X (AbelianDeformGeneratorUnit7Tangent.groupLaw X₀.X)) ⊗[k] I),
      (∀ {R : X₀.X.left.OrderedAffineCover} (P₁ : CechPullback (𝟙 X₀.X) A_F R)
          (P₂ : CechPullback (𝟙 X₀.X) K₀ R) (x : M.homology 1),
        TensorProduct.map (TensorProduct.map (P₂.onH 1) LinearMap.id) LinearMap.id (oM x) =
          TensorProduct.map (TensorProduct.map (P₁.onH 1) LinearMap.id) LinearMap.id
            (sH A_F (eH _ ((HomologicalComplex.homologyMap eF.hom 1).hom x)))) →
      (∀ {R : X₀.X.left.OrderedAffineCover} (P₁ : CechPullback (𝟙 X₀.X) A_J R)
          (P₂ : CechPullback (𝟙 X₀.X) K₀ R) (x : N.homology 1),
        TensorProduct.map (TensorProduct.map (P₂.onH 1) LinearMap.id) LinearMap.id (oN x) =
          TensorProduct.map (TensorProduct.map (P₁.onH 1) LinearMap.id) LinearMap.id
            (sH A_J (eH _ ((HomologicalComplex.homologyMap eJ.hom 1).hom x)))) →
      ∀ (z : M.cycles 1) (v' w' : N.cycles 1),
      (∀ (s : Fin 2 → H.cover.ι) (Q : AffinePair (j ≫ j).left (inter J.opens s))
        (V : X.left.Opens) (hV : V ≤ Q.source)
        (L : CompositeAffinePair j.left (inter F.opens (H.source.index ∘ s))
          (inter F.opens (H.target ∘ s)) V Q.target) (a : Γ(X.left, Q.target)),
        let d := (cechπ J.opens B 1 s).hom
        let c := (cechπ F.opens C 1 (H.target ∘ s)).hom ((M.iCycles 1).hom z)
        let b := (cechπ F.opens C 1 (H.source.index ∘ s)).hom ((M.iCycles 1).hom z)
        restrictIdealCoefficient p I hV (((d ((N.iCycles 1).hom v')).val Q).val a) =
            (compositionPullback hm I L c).val a ∧
          restrictIdealCoefficient p I hV (((d ((N.iCycles 1).hom w')).val Q).val a) =
            (compositionPrecompose hm I L b).val a) →
      oN ((N.homologyπ 1).hom v') = TensorProduct.map
          (TensorProduct.map c₀ LinearMap.id) LinearMap.id (oM ((M.homologyπ 1).hom z)) ∧
        oN ((N.homologyπ 1).hom w') = TensorProduct.map
          (TensorProduct.map LinearMap.id l₀) LinearMap.id (oM ((M.homologyπ 1).hom z)) := by
  letI : HasProducts.{u} (ModuleCat.{u} S) :=
    fun D => ModuleCat.hasLimitsOfShape (J := Discrete D) (R := S)
  letI := sectionAlg X₀.X.hom U
  intro J A_F A_J M N B C G E eF eJ sH eH heHmap heHcoeff oM oN ho hN z v' w' hpoint
  let H₀ := preimageMorphismCover φ φ hm₀ hAffine hAffine H
  let P : CechPullback m₀ A_F A_J :=
    cechPullbackOfCharts m₀ A_F A_J H.target H₀.le_preimage
  let Q : CechPullback (𝟙 X₀.X) A_F A_J :=
    cechPullbackOfCharts (𝟙 X₀.X) A_F A_J H.source.index fun i => by
      change A_J.U i ≤ (𝟙 X₀.X.left) ⁻¹ᵁ A_F.U (H.source.index i)
      rw [Scheme.Hom.id_preimage]
      exact φ.preimage_mono (H.source.le_open i)
  let T := coordinates.coefficients
  let D : T ⟶ T := ModuleCat.ofHom (eL.toLinearMap ∘ₗ
    (AbelianDeformGeneratorUnit7Tangent.tangentDifferential m₀ (MonObj.one_comp m₀)).rTensor I ∘ₗ
      eL.symm.toLinearMap)
  let τ := NatTrans.mapHomologicalComplex (Functor.whiskerRight
    ((MonoidalCategory.tensoringRight (ModuleCat.{u} k)).map D)
    (ModuleCat.restrictScalars (ρ : S →+* k))) (ComplexShape.up ℕ)
  have hvc := composite_pullback_cochain_coords_left ρ I hI X₀ p φ hφ j hm m₀ hm₀
    F H hAffine hU ε hunit coordinates e₁ he₁ e₂ he₂ P rfl z v'
    (fun s A V hV L a => (hpoint s A V hV L a).1)
  have hwc := composite_precompose_cochain_coords_left ρ I hI X₀ p φ hφ j hm m₀ hm₀
    F H hAffine hU ε hunit coordinates e₁ he₁ e₂ he₂ eL heL Q rfl z w'
    (fun s A V hV L a => (hpoint s A V hV L a).2)
  have hvG := (cochainHomology_eq_of_cycleImages eJ.hom (eF.hom ≫ E.map P.cochain) v' z hvc).trans
    (ConcreteCategory.congr_hom (HomologicalComplex.homologyMap_comp eF.hom (E.map P.cochain) 1)
      ((M.homologyπ 1).hom z))
  have hwG := (cochainHomology_eq_of_cycleImages eJ.hom
      (eF.hom ≫ E.map Q.cochain ≫ τ.app (structureCech X₀.X A_J)) w' z hwc).trans
    ((ConcreteCategory.congr_hom (HomologicalComplex.homologyMap_comp eF.hom
      (E.map Q.cochain ≫ τ.app (structureCech X₀.X A_J)) 1) ((M.homologyπ 1).hom z)).trans
      (ConcreteCategory.congr_hom (HomologicalComplex.homologyMap_comp (E.map Q.cochain)
        (τ.app (structureCech X₀.X A_J)) 1) _))
  have hvT := (congrArg (eH (structureCech X₀.X A_J)) hvG).trans (heHmap _ _ P.cochain _)
  have hwT := (congrArg (eH (structureCech X₀.X A_J)) hwG).trans ((heHcoeff D _ _).trans
    (congrArg (D.hom.lTensor _) (heHmap _ _ Q.cochain _)))
  have hz := eq_coverLieTransport_of_forall_refinement eL A_F K₀
    (eH (structureCech X₀.X A_F)
      ((HomologicalComplex.homologyMap eF.hom 1).hom ((M.homologyπ 1).hom z)))
    (oM ((M.homologyπ 1).hom z)) (fun P₁ P₂ => ho P₁ P₂ ((M.homologyπ 1).hom z))
  have hv' := eq_coverLieTransport_of_forall_refinement eL A_J K₀
    (eH (structureCech X₀.X A_J)
      ((HomologicalComplex.homologyMap eJ.hom 1).hom ((N.homologyπ 1).hom v')))
    (oN ((N.homologyπ 1).hom v')) (fun P₁ P₂ => hN P₁ P₂ ((N.homologyπ 1).hom v'))
  have hw' := eq_coverLieTransport_of_forall_refinement eL A_J K₀
    (eH (structureCech X₀.X A_J)
      ((HomologicalComplex.homologyMap eJ.hom 1).hom ((N.homologyπ 1).hom w')))
    (oN ((N.homologyπ 1).hom w')) (fun P₁ P₂ => hN P₁ P₂ ((N.homologyπ 1).hom w'))
  have ht := coverLieTransport_pullback_and_differential (K₀ := K₀) eL m₀
    (MonObj.one_comp m₀) P Q c₀ hc₀ l₀ hl₀ (eH (structureCech X₀.X A_F)
      ((HomologicalComplex.homologyMap eF.hom 1).hom ((M.homologyπ 1).hom z)))
  exact ⟨hv'.trans ((congrArg (coverLieTransport eL A_J K₀) hvT).trans
      (ht.1.trans (congrArg _ hz.symm))),
    hw'.trans ((congrArg (coverLieTransport eL A_J K₀) hwT).trans
      (ht.2.trans (congrArg _ hz.symm)))⟩

-- applications of S4 and the match of the pointwise hypothesis take most of the remainder.
set_option maxHeartbeats 800000 in
theorem invariant_degreeOne_composite_summands_aux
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
          TensorProduct.map (TensorProduct.map LinearMap.id (ops.lie j)) LinearMap.id o := by
  letI : HasProducts.{u} (ModuleCat.{u} R') :=
    fun D => ModuleCat.hasLimitsOfShape (J := Discrete D) (R := R')
  intro p I J M N B C z v' w' hpoint
  let Y := BC[ρ].obj X
  let _ : GrpObj Y := Functor.grpObjObj (F := BC[ρ]) (G := X)
  let _ : IsCommMonObj Y := Functor.isCommMonObj_obj (F := BC[ρ]) (M := X)
  let X₀ : CommGrp (Over (Spec (CommRingCat.of k))) := { X := Y }
  let φ : Y.left ⟶ X.left := pullback.fst X.hom σ[(ρ : R →+* k)]
  let ρ' : R' →ₐ[k] k := ρ.comp π
  have hbase : IsPullback φ Y.hom X.hom σ[(ρ : R →+* k)] := IsPullback.of_hasPullback _ _
  haveI : IsClosedImmersion σ[(π : R' →+* R)] := IsClosedImmersion.spec_of_surjective _ hπ
  have hcomp : σ[(ρ' : R' →+* k)] = σ[(ρ : R →+* k)] ≫ σ[(π : R' →+* R)] :=
    Spec.map_comp (CommRingCat.ofHom (π : R' →+* R)) (CommRingCat.ofHom (ρ : R →+* k))
  have hφ : IsPullback φ Y.hom p σ[(ρ' : R' →+* k)] := by
    rw [hcomp]
    exact HodgeLean.Foundations.BundleThom.i1_isPullback_postcompose_mono hbase _
  let _ : IsAffine (terminal (Scheme.{u})) :=
    IsAffine.of_isIso (specULiftZIsTerminal.uniqueUpToIso terminalIsTerminal).inv
  let _ : X.left.IsSeparated := ⟨by rw [← terminal.comp_from X.hom]; infer_instance⟩
  haveI : IsSeparated Y.hom := MorphismProperty.of_isPullback (P := @IsSeparated) hbase inferInstance
  let _ : Y.left.IsSeparated := ⟨by rw [← terminal.comp_from Y.hom]; infer_instance⟩
  haveI : LocallyOfFiniteType Y.hom :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) hbase inferInstance
  haveI : IsAffineHom φ := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @IsAffineHom) hbase.flip (isAffineHom_of_isAffine σ[(ρ : R →+* k)])
  have hAffine (V : X.left.Opens) (hV : IsAffineOpen V) : IsAffineOpen (φ ⁻¹ᵁ V) :=
    hV.preimage φ
  let m₀ : Y ⟶ Y := BC[ρ].map j
  haveI : IsMonHom m₀ := inferInstanceAs (IsMonHom (BC[ρ].map j))
  have hm₀ : m₀.left ≫ φ = φ ≫ j.left := pullback.lift_fst _ _ _
  have hj₂ : (j ≫ j).left ≫ p = p := by
    change (j.left ≫ j.left) ≫ p = p
    rw [Category.assoc, hj, hj]
  have hm₀₂ : (m₀ ≫ m₀).left ≫ φ = φ ≫ (j ≫ j).left := by
    change (m₀.left ≫ m₀.left) ≫ φ = φ ≫ (j.left ≫ j.left)
    rw [Category.assoc, hm₀, ← Category.assoc, hm₀, Category.assoc]
  have hx₀ := exists_affineOpenOver_unit X₀
  let U := hx₀.choose
  have hx₁ := hx₀.choose_spec
  have hU : IsAffineOpen U := hx₁.choose
  have hx₂ := hx₁.choose_spec
  let ε := hx₂.choose
  have hunit := hx₂.choose_spec
  letI := sectionAlg Y.hom U
  haveI : Algebra.FiniteType k Γ(Y.left, U) :=
    (Y.hom.finiteType_appLE (isAffineOpen_top _) hU le_top).comp
      (RingHom.FiniteType.of_surjective (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
        (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv.surjective)
  let coordinates := (exists_augmentation_derivation_tensorCoordinates (I := I) ε).some
  have hxL := exists_lie_coefficients_equiv_aux I X₀ hU ε hunit coordinates
  let eL := hxL.choose
  have heL := hxL.choose_spec
  have hy₁ := exists_closedFibre_derivationsAlongOn_tensorCoordinates ρ' I hsmall
    X₀ p φ hφ j.left hj m₀ hm₀ hU ε hunit coordinates
  let e₁ := hy₁.choose
  have he₁ := hy₁.choose_spec
  have hy₂ := exists_closedFibre_derivationsAlongOn_tensorCoordinates ρ' I hsmall
    X₀ p φ hφ (j ≫ j).left hj₂ (m₀ ≫ m₀) hm₀₂ hU ε hunit coordinates
  let e₂ := hy₂.choose
  have he₂ := hy₂.choose_spec
  have hxH := exists_homology_coefficientFunctor_equiv_aux (ρ' : R' →+* k) coordinates.coefficients 1
  let eH := hxH.choose
  have heH := hxH.choose_spec.1
  have heHmap := hxH.choose_spec.2.1
  have heHcoeff := hxH.choose_spec.2.2
  have he₂j : IsAlongTensorCoordinates ρ' I X₀ p φ (j ≫ j).left (BC[ρ].map (j ≫ j))
      hU ε hunit coordinates e₂ :=
    ((BC[ρ]).map_comp j j).symm ▸ he₂
  exact closedFibre_composite_summands ρ' I hsmall X₀ p φ hφ j hj m₀ hm₀ F H hAffine hU ε hunit
    coordinates e₁ he₁ e₂ he₂ eL heL K₀ (ops.coherent j)
    (fun _ p q w => ops.coherent_pullback j p q w) (ops.lie j) (ops.lie_tangentPoint j)
    eH heHmap heHcoeff (coord.equiv j F K₀) (coord.equiv (j ≫ j) J K₀)
    (invariantDefectCoordinates_refine_eq_aux π ρ hπ hsmall X K coord
      hAffine hU ε hunit coordinates eL heL eH heH j F e₁ he₁)
    (invariantDefectCoordinates_refine_eq_aux π ρ hπ hsmall X K coord
      hAffine hU ε hunit coordinates eL heL eH heH (j ≫ j) J e₂ he₂j)
    z v' w' hpoint

end

#print axioms exists_lie_coefficients_equiv_aux
#print axioms closedFibreCech_endomorphism_faces_aux
#print axioms invariantDefectCoordinates_refine_eq_aux
#print axioms compositeTupleOpen_components
#print axioms compositePullback_tensorCoefficient_square
#print axioms compositePrecompose_descended
#print axioms compositeTupleSections_projection
#print axioms compositePullback_chartTensor
#print axioms compositePrecompose_coefficientDifferential
#print axioms compositePrecompose_chartTensor
#print axioms composite_pullback_cochain_coords
#print axioms composite_precompose_cochain_coords
#print axioms closedFibre_composite_summands
#print axioms invariant_degreeOne_composite_summands_aux

end HodgeLean.Foundations.Library.Families.AbelianDeformGenerator
